/-
Copyright (c) 2026 Aeneas-Unsafe Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LeanDev.LLBCSharp.IrisWP.StateRelSoundNestedLift

/-!
# Stage 1b Lifting for Remaining Non-Reborrow `StateRelITree` Constructors

This companion module completes the Stage 1b lifting of all remaining Stage 1a
non-reborrow `StateRelITree` constructors onto `NestedReorgBaseWF` and
`OwnStateNestedBaseFrameAt`:

1. Hole / Env / Shared-Loan & Borrow rules:
   - `botCongr`, `borrowCongr` (with `hnotInBor` guard)
   - `anonValue`, `freshSharedBorrow`, `absEndSharedLoan`
   - `toSymbolic`, `moveValue`, `freshMutLoan`, `reborrowMutBorrow`, `freshSharedLoan`
2. Projector / Abstraction-Structure / Substitution rules:
   - `absPermProjs` (with `hnoTail`), `toAbs` (with `hctx_fresh`),
     `mergeAbs` (with `hnoTail` + `hnoCancelLoan`),
     `substLoan` (with `hnoNested_old`), `toSymbolicWithBorrows` (with `hctx_fresh`),
     `substSymB`.
-/

namespace LeanDev.LLBCSharp.IrisWP

open _root_.Iris _root_.Iris.Std _root_.Iris.Algebra _root_.Iris.BI
open _root_.Iris.ProofMode
open LeanDev.LLBC.Iris
open LLBCSharp

/-! ### Shared Pure & `OwnValLoanFrac` Helpers -/

private theorem state_containsSym_of_projBorrows_lift {Ω : State} {A : RegionAbs} {σ : SymId}
    {τ : Ty} {R : List RegionVar} (hA : A ∈ Ω.abs) (hp : AbsProj.projBorrows σ τ R ∈ A.projs) :
    Ω.containsSym σ :=
  .inr ⟨A, hA, by
    simp only [RegionAbs.containsSym, RegionAbs.containsProjsSym, Bool.or_eq_true, List.any_eq_true]
    exact .inr ⟨.projBorrows σ τ R, hp, by simp [AbsProj.containsSym]⟩⟩

private theorem abs_map_projs_of_update_lift {Ω Ω' : State} {h : Hole} {w : Val}
    (hupd : Ω.update h w = some Ω') :
    Ω'.abs.map RegionAbs.projs = Ω.abs.map RegionAbs.projs := by
  rcases State.update_eq_root_cases hupd with ⟨i, rfl, _, rfl⟩ | ⟨v_r, v_r', _, _, hrupd⟩
  · rfl
  · cases hr : h.root with
    | id i =>
      simp only [Hole.ofRoot, hr, State.update, Option.some.injEq] at hrupd
      subst hrupd; rfl
    | abs aid idx =>
      simp only [Hole.ofRoot, hr, State.update] at hrupd
      cases hfa : Ω.findAbs? aid with
      | none => simp [hfa] at hrupd
      | some A =>
        simp only [hfa] at hrupd
        split at hrupd <;> try contradiction
        simp only [Option.some.injEq] at hrupd
        subst hrupd
        simp only [State.updateAbsVals, List.map_map]
        exact List.map_congr_left fun B _ => by dsimp only [Function.comp_def]; split <;> rfl

private theorem extSymCtxPin_of_update_lift {S_sym_ext S_sym : SymCtx} {Ω Ω' : State} {h : Hole} {w : Val}
    (hpin : ExtSymCtxPin S_sym_ext S_sym Ω) (hupd : Ω.update h w = some Ω')
    (hw : ∀ σ, (∃ B ∈ Ω.abs, ∃ τ R, AbsProj.projBorrows σ τ R ∈ B.projs) →
      ¬ Ω.containsValsSym σ → w.containsSym σ = Bool.false) :
    ExtSymCtxPin S_sym_ext S_sym Ω' := by
  intro σ sr hs
  obtain ⟨⟨B, hB, τ, R, hp⟩, hnopl, hnv, hS⟩ := hpin σ sr hs
  have hprojs := abs_map_projs_of_update_lift hupd
  have hex : ∃ B' ∈ Ω'.abs, ∃ τ' R', AbsProj.projBorrows σ τ' R' ∈ B'.projs := by
    have hmem_p : B.projs ∈ Ω.abs.map RegionAbs.projs := List.mem_map_of_mem hB
    rw [← hprojs] at hmem_p
    rcases List.mem_map.mp hmem_p with ⟨B', hB', hB'eq⟩
    exact ⟨B', hB', τ, R, hB'eq ▸ hp⟩
  refine ⟨hex, ?_, fun hc => ?_, hS⟩
  · intro C hC p hpc hpl
    have hmem_p : C.projs ∈ Ω'.abs.map RegionAbs.projs := List.mem_map_of_mem hC
    rw [hprojs] at hmem_p
    rcases List.mem_map.mp hmem_p with ⟨C₀, hC₀, hC₀eq⟩
    exact hnopl C₀ hC₀ p (hC₀eq ▸ hpc) hpl
  · rcases EnvStateITree.containsValsSym_of_update hupd hc with hwc | hΩc
    · exact absurd hwc (by simp [hw σ ⟨B, hB, τ, R, hp⟩ hnv])
    · exact hnv hΩc

private theorem extSymCtxPin_set_lift {S_sym_ext S_sym : SymCtx} {Ω : State} {id : Ident} {w : Val}
    (hpin : ExtSymCtxPin S_sym_ext S_sym Ω)
    (hw : ∀ σ, (∃ B ∈ Ω.abs, ∃ τ R, AbsProj.projBorrows σ τ R ∈ B.projs) →
      ¬ Ω.containsValsSym σ → w.containsSym σ = Bool.false) :
    ExtSymCtxPin S_sym_ext S_sym (Ω.set id w) := by
  intro σ sr hs
  obtain ⟨⟨B, hB, τ, R, hp⟩, hnopl, hnv, hS⟩ := hpin σ sr hs
  refine ⟨⟨B, hB, τ, R, hp⟩, hnopl, fun hc => ?_, hS⟩
  rcases EnvStateITree.containsValsSym_set hc with hwc | hΩc
  · exact absurd hwc (by simp [hw σ ⟨B, hB, τ, R, hp⟩ hnv])
  · exact hnv hΩc

private theorem val_containsLoan_of_update_lift {v_r v_r' u w : Val} {vh : ValHole} {ℓ : Loan}
    (hvl : v_r.lookup vh = some u) (hvu : v_r.update vh w = some v_r')
    (hw : w.containsLoan ℓ = u.containsLoan ℓ) :
    v_r'.containsLoan ℓ = v_r.containsLoan ℓ := by
  induction v_r generalizing vh v_r' with
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | symB _ _ | ignored _ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, _, rfl⟩
    · cases hvl; cases hvu; exact hw
    · rw [Val.lookup_prepend] at hvl; cases δ₀ <;> cases hvl
  | left z _ ih | right z _ ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · cases hvl; cases hvu; exact hw
    · rw [Val.lookup_prepend] at hvl; rw [Val.update_prepend] at hvu
      cases δ₀ <;> simp only [Val.lookup, Option.map_eq_some_iff] at hvl hvu <;> try contradiction
      rcases hvu with ⟨z', hup, rfl⟩; simpa [Val.containsLoan] using ih hvl hup
  | borrowMut ℓ' z ih | loanShr ℓ' z ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · cases hvl; cases hvu; exact hw
    · rw [Val.lookup_prepend] at hvl; rw [Val.update_prepend] at hvu
      cases δ₀ <;> simp only [Val.lookup, Option.map_eq_some_iff] at hvl hvu <;> try contradiction
      rcases hvu with ⟨z', hup, rfl⟩; simp [Val.containsLoan, ih hvl hup]
  | pair z₀ z₁ ih₀ ih₁ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · cases hvl; cases hvu; exact hw
    · rw [Val.lookup_prepend] at hvl; rw [Val.update_prepend] at hvu
      cases δ₀ <;> simp only [Val.lookup, Option.map_eq_some_iff] at hvl hvu <;> try contradiction
      · rcases hvu with ⟨z₀', hup, rfl⟩; simp [Val.containsLoan, ih₀ hvl hup]
      · rcases hvu with ⟨z₁', hup, rfl⟩; simp [Val.containsLoan, ih₁ hvl hup]

private theorem val_containsLoanMut_of_update_lift {v_r v_r' u w : Val} {vh : ValHole} {ℓ : Loan}
    (hvl : v_r.lookup vh = some u) (hvu : v_r.update vh w = some v_r')
    (hw : w.containsLoanMut ℓ = u.containsLoanMut ℓ) :
    v_r'.containsLoanMut ℓ = v_r.containsLoanMut ℓ := by
  induction v_r generalizing vh v_r' with
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | symB _ _ | ignored _ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, _, rfl⟩
    · cases hvl; cases hvu; exact hw
    · rw [Val.lookup_prepend] at hvl; cases δ₀ <;> cases hvl
  | left z _ ih | right z _ ih | borrowMut _ z ih | loanShr _ z ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · cases hvl; cases hvu; exact hw
    · rw [Val.lookup_prepend] at hvl; rw [Val.update_prepend] at hvu
      cases δ₀ <;> simp only [Val.lookup, Option.map_eq_some_iff] at hvl hvu <;> try contradiction
      rcases hvu with ⟨z', hup, rfl⟩; simpa [Val.containsLoanMut] using ih hvl hup
  | pair z₀ z₁ ih₀ ih₁ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · cases hvl; cases hvu; exact hw
    · rw [Val.lookup_prepend] at hvl; rw [Val.update_prepend] at hvu
      cases δ₀ <;> simp only [Val.lookup, Option.map_eq_some_iff] at hvl hvu <;> try contradiction
      · rcases hvu with ⟨z₀', hup, rfl⟩; simp [Val.containsLoanMut, ih₀ hvl hup]
      · rcases hvu with ⟨z₁', hup, rfl⟩; simp [Val.containsLoanMut, ih₁ hvl hup]

private theorem valHasNoBorrowMutAndLoans_of_update_lift {v_r v_r' u w : Val} {vh : ValHole}
    (hvl : v_r.lookup vh = some u) (hvu : v_r.update vh w = some v_r')
    (hw : valHasNoBorrowMutAndLoans w = valHasNoBorrowMutAndLoans u) :
    valHasNoBorrowMutAndLoans v_r' = valHasNoBorrowMutAndLoans v_r := by
  induction v_r generalizing vh v_r' with
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | symB _ _ | ignored _ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, _, rfl⟩
    · cases hvl; cases hvu; exact hw
    · rw [Val.lookup_prepend] at hvl; cases δ₀ <;> cases hvl
  | left z _ ih | right z _ ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · cases hvl; cases hvu; exact hw
    · rw [Val.lookup_prepend] at hvl; rw [Val.update_prepend] at hvu
      cases δ₀ <;> simp only [Val.lookup, Option.map_eq_some_iff] at hvl hvu <;> try contradiction
      rcases hvu with ⟨z', hup, rfl⟩; simpa [valHasNoBorrowMutAndLoans] using ih hvl hup
  | borrowMut _ _ _ | loanShr _ _ _ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · cases hvl; cases hvu; exact hw
    · rw [Val.lookup_prepend] at hvl; rw [Val.update_prepend] at hvu
      cases δ₀ <;> simp only [Val.lookup, Option.map_eq_some_iff] at hvl hvu <;> try contradiction
      rcases hvu with ⟨z', hup, rfl⟩; rfl
  | pair z₀ z₁ ih₀ ih₁ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · cases hvl; cases hvu; exact hw
    · rw [Val.lookup_prepend] at hvl; rw [Val.update_prepend] at hvu
      cases δ₀ <;> simp only [Val.lookup, Option.map_eq_some_iff] at hvl hvu <;> try contradiction
      · rcases hvu with ⟨z₀', hup, rfl⟩; simp [valHasNoBorrowMutAndLoans, ih₀ hvl hup]
      · rcases hvu with ⟨z₁', hup, rfl⟩; simp [valHasNoBorrowMutAndLoans, ih₁ hvl hup]

private theorem valAllSymBs_perm_of_update_lift {v_r v_r' u w : Val} {vh : ValHole}
    (hvl : v_r.lookup vh = some u) (hvu : v_r.update vh w = some v_r')
    (hp : (valAllSymBs w).Perm (valAllSymBs u)) :
    (valAllSymBs v_r').Perm (valAllSymBs v_r) := by
  induction v_r generalizing vh v_r' with
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | symB _ _ | ignored _ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, _, rfl⟩
    · cases hvl; cases hvu; exact hp
    · rw [Val.lookup_prepend] at hvl; cases δ₀ <;> cases hvl
  | left z _ ih | right z _ ih | borrowMut _ z ih | loanShr _ z ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · cases hvl; cases hvu; exact hp
    · rw [Val.lookup_prepend] at hvl; rw [Val.update_prepend] at hvu
      cases δ₀ <;> simp only [Val.lookup, Option.map_eq_some_iff] at hvl hvu <;> try contradiction
      all_goals rcases hvu with ⟨z', hup, rfl⟩; simpa [valAllSymBs] using ih hvl hup
  | pair z₀ z₁ ih₀ ih₁ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · cases hvl; cases hvu; exact hp
    · rw [Val.lookup_prepend] at hvl; rw [Val.update_prepend] at hvu
      cases δ₀ <;> simp only [Val.lookup, Option.map_eq_some_iff] at hvl hvu <;> try contradiction
      · rcases hvu with ⟨z₀', hup, rfl⟩; exact (ih₀ hvl hup).append_right _
      · rcases hvu with ⟨z₁', hup, rfl⟩; exact (ih₁ hvl hup).append_left _

private theorem val_activeBorrowMutTys_of_update_lift {v_r v_r' u w : Val} {vh : ValHole}
    (hnb : valHoleHasBorrowMut vh = Bool.false)
    (hvl : v_r.lookup vh = some u) (hvu : v_r.update vh w = some v_r')
    (hw : activeBorrowMutTys w = activeBorrowMutTys u) :
    activeBorrowMutTys v_r' = activeBorrowMutTys v_r := by
  induction v_r generalizing vh v_r' with
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | symB _ _ | ignored _ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, _, rfl⟩
    · cases hvl; cases hvu; exact hw
    · rw [Val.lookup_prepend] at hvl; cases δ₀ <;> cases hvl
  | left z _ ih | right z _ ih | loanShr _ z ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · cases hvl; cases hvu; exact hw
    · have hnb' : valHoleHasBorrowMut vh' = Bool.false := by
        rw [valHoleHasBorrowMut_prepend] at hnb
        cases δ₀ <;> simp_all
      rw [Val.lookup_prepend] at hvl; rw [Val.update_prepend] at hvu
      cases δ₀ <;> simp only [Val.lookup, Option.map_eq_some_iff] at hvl hvu <;> try contradiction
      all_goals rcases hvu with ⟨z', hup, rfl⟩; simpa [activeBorrowMutTys] using ih hnb' hvl hup
  | borrowMut ℓ₀ z _ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · cases hvl; cases hvu; exact hw
    · rw [Val.lookup_prepend] at hvl; rw [Val.update_prepend] at hvu
      cases δ₀ <;> simp only [Val.lookup, Option.map_eq_some_iff] at hvl hvu <;> try contradiction
      rw [valHoleHasBorrowMut_prepend] at hnb; cases hnb
  | pair z₀ z₁ ih₀ ih₁ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · cases hvl; cases hvu; exact hw
    · have hnb' : valHoleHasBorrowMut vh' = Bool.false := by
        rw [valHoleHasBorrowMut_prepend] at hnb
        cases δ₀ <;> simp_all
      rw [Val.lookup_prepend] at hvl; rw [Val.update_prepend] at hvu
      cases δ₀ <;> simp only [Val.lookup, Option.map_eq_some_iff] at hvl hvu <;> try contradiction
      · rcases hvu with ⟨z₀', hup, rfl⟩; simp [activeBorrowMutTys, ih₀ hnb' hvl hup]
      · rcases hvu with ⟨z₁', hup, rfl⟩; simp [activeBorrowMutTys, ih₁ hnb' hvl hup]

section IrisHoleAndValCongr

variable {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]

private theorem ownShrPayload_congr_at_hole_lift {γt : LLBC.ThreadId} {L : Loan → LLBC.Loan}
    {S : ShrCtx} {ρ : DataEnv} {S_sym : SymCtx} {v_r v_r' u w : Val} {vh : ValHole}
    (hshr : ∀ {q a fb fl u_llbc hu},
      OwnShrPayload (GF := GF) γt L S ρ q a fb fl u u_llbc hu S_sym ⊢
        OwnShrPayload γt L S ρ q a fb fl w u_llbc hu S_sym)
    (hvl : v_r.lookup vh = some u) (hvu : v_r.update vh w = some v_r') :
    ∀ {q a fb fl v_llbc hv},
      OwnShrPayload (GF := GF) γt L S ρ q a fb fl v_r v_llbc hv S_sym ⊢
        OwnShrPayload γt L S ρ q a fb fl v_r' v_llbc hv S_sym := by
  induction v_r generalizing vh v_r' with
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | symB _ _ | ignored _ =>
    intro q a fb fl v_llbc hv
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, _, rfl⟩
    · cases hvl; cases hvu; exact hshr
    · rw [Val.lookup_prepend] at hvl; cases δ₀ <;> cases hvl
  | left z τ₁ ih =>
    intro q a fb fl v_llbc hv
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · cases hvl; cases hvu; exact hshr
    · rw [Val.lookup_prepend] at hvl; rw [Val.update_prepend] at hvu
      cases δ₀ <;> simp only [Val.lookup, Option.map_eq_some_iff] at hvl hvu <;> try contradiction
      rcases hvu with ⟨z', hup, rfl⟩
      dsimp only [OwnShrPayload]
      iintro ⟨%vl₀, %τ₁', %hv₀, %hp, Htag, Hz, Hpad⟩
      iexists vl₀, τ₁', hv₀; isplitl []; · ipureintro; exact hp
      iframe Htag Hpad; iapply (ih hvl hup) $$ Hz
  | right z τ₀ ih =>
    intro q a fb fl v_llbc hv
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · cases hvl; cases hvu; exact hshr
    · rw [Val.lookup_prepend] at hvl; rw [Val.update_prepend] at hvu
      cases δ₀ <;> simp only [Val.lookup, Option.map_eq_some_iff] at hvl hvu <;> try contradiction
      rcases hvu with ⟨z', hup, rfl⟩
      dsimp only [OwnShrPayload]
      iintro ⟨%vl₀, %τ₀', %hv₀, %hp, Htag, Hz, Hpad⟩
      iexists vl₀, τ₀', hv₀; isplitl []; · ipureintro; exact hp
      iframe Htag Hpad; iapply (ih hvl hup) $$ Hz
  | borrowMut ℓ₀ z ih =>
    intro q a fb fl v_llbc hv
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · cases hvl; cases hvu; exact hshr
    · rw [Val.lookup_prepend] at hvl; rw [Val.update_prepend] at hvu
      cases δ₀ <;> simp only [Val.lookup, Option.map_eq_some_iff] at hvl hvu <;> try contradiction
      rcases hvu with ⟨z', hup, rfl⟩
      dsimp only [OwnShrPayload]
      iintro ⟨%a', %vi, %hp, Haddr, Hc, Hz⟩
      iexists a', vi; isplitl []; · ipureintro; exact hp
      iframe Haddr Hc; iapply (ih hvl hup) $$ Hz
  | loanShr ℓ₀ z ih =>
    intro q a fb fl v_llbc hv
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · cases hvl; cases hvu; exact hshr
    · rw [Val.lookup_prepend] at hvl; rw [Val.update_prepend] at hvu
      cases δ₀ <;> simp only [Val.lookup, Option.map_eq_some_iff] at hvl hvu <;> try contradiction
      rcases hvu with ⟨z', hup, rfl⟩
      dsimp only [OwnShrPayload]
      iintro ⟨%qk, %qo, %vi, %fli, %hp, Haddr, Hz⟩
      iexists qk, qo, vi, fli; isplitl []; · ipureintro; exact hp
      iframe Haddr; iapply (ih hvl hup) $$ Hz
  | pair z₀ z₁ ih₀ ih₁ =>
    intro q a fb fl v_llbc hv
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · cases hvl; cases hvu; exact hshr
    · rw [Val.lookup_prepend] at hvl; rw [Val.update_prepend] at hvu
      cases δ₀ <;> simp only [Val.lookup, Option.map_eq_some_iff] at hvl hvu <;> try contradiction
      · rcases hvu with ⟨z₀', hup, rfl⟩
        dsimp only [OwnShrPayload]
        iintro ⟨%vl₀, %vl₁, %hv₀, %hv₁, %fb₀, %fb₁, %fl₀, %fl₁, %hp, H₀, H₁⟩
        iexists vl₀, vl₁, hv₀, hv₁, fb₀, fb₁, fl₀, fl₁; isplitl []; · ipureintro; exact hp
        iframe H₁; iapply (ih₀ hvl hup) $$ H₀
      · rcases hvu with ⟨z₁', hup, rfl⟩
        dsimp only [OwnShrPayload]
        iintro ⟨%vl₀, %vl₁, %hv₀, %hv₁, %fb₀, %fb₁, %fl₀, %fl₁, %hp, H₀, H₁⟩
        iexists vl₀, vl₁, hv₀, hv₁, fb₀, fb₁, fl₀, fl₁; isplitl []; · ipureintro; exact hp
        iframe H₀; iapply (ih₁ hvl hup) $$ H₁

private theorem ownValLoanFrac_congr_at_hole_lift {γt : LLBC.ThreadId} {L : Loan → LLBC.Loan}
    {S : ShrCtx} {ρ : DataEnv} {S_sym : SymCtx} {v_r v_r' u w : Val} {vh : ValHole}
    (hvlf : ∀ {fb fl u_llbc hu},
      OwnValLoanFrac (GF := GF) γt L S ρ fb fl u u_llbc hu S_sym ⊢
        OwnValLoanFrac γt L S ρ fb fl w u_llbc hu S_sym)
    (hshr : ∀ {q a fb fl u_llbc hu},
      OwnShrPayload (GF := GF) γt L S ρ q a fb fl u u_llbc hu S_sym ⊢
        OwnShrPayload γt L S ρ q a fb fl w u_llbc hu S_sym)
    (hvl : v_r.lookup vh = some u) (hvu : v_r.update vh w = some v_r') :
    ∀ {fb fl v_llbc hv},
      OwnValLoanFrac (GF := GF) γt L S ρ fb fl v_r v_llbc hv S_sym ⊢
        OwnValLoanFrac γt L S ρ fb fl v_r' v_llbc hv S_sym := by
  induction v_r generalizing vh v_r' with
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | symB _ _ | ignored _ =>
    intro fb fl v_llbc hv
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, _, rfl⟩
    · cases hvl; cases hvu; exact hvlf
    · rw [Val.lookup_prepend] at hvl; cases δ₀ <;> cases hvl
  | left z τ₁ ih =>
    intro fb fl v_llbc hv
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · cases hvl; cases hvu; exact hvlf
    · rw [Val.lookup_prepend] at hvl; rw [Val.update_prepend] at hvu
      cases δ₀ <;> simp only [Val.lookup, Option.map_eq_some_iff] at hvl hvu <;> try contradiction
      rcases hvu with ⟨z', hup, rfl⟩
      dsimp only [OwnValLoanFrac]
      iintro ⟨%vl₀, %τ₁', %hv₀, %hp, Hz⟩
      iexists vl₀, τ₁', hv₀; isplitl []; · ipureintro; exact hp
      iapply (ih hvl hup) $$ Hz
  | right z τ₀ ih =>
    intro fb fl v_llbc hv
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · cases hvl; cases hvu; exact hvlf
    · rw [Val.lookup_prepend] at hvl; rw [Val.update_prepend] at hvu
      cases δ₀ <;> simp only [Val.lookup, Option.map_eq_some_iff] at hvl hvu <;> try contradiction
      rcases hvu with ⟨z', hup, rfl⟩
      dsimp only [OwnValLoanFrac]
      iintro ⟨%vl₀, %τ₀', %hv₀, %hp, Hz⟩
      iexists vl₀, τ₀', hv₀; isplitl []; · ipureintro; exact hp
      iapply (ih hvl hup) $$ Hz
  | borrowMut ℓ₀ z ih =>
    intro fb fl v_llbc hv
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · cases hvl; cases hvu; exact hvlf
    · rw [Val.lookup_prepend] at hvl; rw [Val.update_prepend] at hvu
      cases δ₀ <;> simp only [Val.lookup, Option.map_eq_some_iff] at hvl hvu <;> try contradiction
      rcases hvu with ⟨z', hup, rfl⟩
      dsimp only [OwnValLoanFrac]
      iintro ⟨%vi, %hp, Hz⟩
      iexists vi; isplitl []; · ipureintro; exact hp
      iapply (ih hvl hup) $$ Hz
  | loanShr ℓ₀ z _ =>
    intro fb fl v_llbc hv
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · cases hvl; cases hvu; exact hvlf
    · rw [Val.lookup_prepend] at hvl; rw [Val.update_prepend] at hvu
      cases δ₀ <;> simp only [Val.lookup, Option.map_eq_some_iff] at hvl hvu <;> try contradiction
      rcases hvu with ⟨z', hup, rfl⟩
      dsimp only [OwnValLoanFrac]
      iintro ⟨%qk, %qo, %a, %vi, %fli, %hp, Haddr, Hz⟩
      iexists qk, qo, a, vi, fli; isplitl []; · ipureintro; exact hp
      iframe Haddr; iapply (ownShrPayload_congr_at_hole_lift hshr hvl hup) $$ Hz
  | pair z₀ z₁ ih₀ ih₁ =>
    intro fb fl v_llbc hv
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · cases hvl; cases hvu; exact hvlf
    · rw [Val.lookup_prepend] at hvl; rw [Val.update_prepend] at hvu
      cases δ₀ <;> simp only [Val.lookup, Option.map_eq_some_iff] at hvl hvu <;> try contradiction
      · rcases hvu with ⟨z₀', hup, rfl⟩
        dsimp only [OwnValLoanFrac]
        iintro ⟨%vl₀, %vl₁, %hv₀, %hv₁, %fb₀, %fb₁, %fl₀, %fl₁, %hp, H₀, H₁⟩
        iexists vl₀, vl₁, hv₀, hv₁, fb₀, fb₁, fl₀, fl₁; isplitl []; · ipureintro; exact hp
        iframe H₁; iapply (ih₀ hvl hup) $$ H₀
      · rcases hvu with ⟨z₁', hup, rfl⟩
        dsimp only [OwnValLoanFrac]
        iintro ⟨%vl₀, %vl₁, %hv₀, %hv₁, %fb₀, %fb₁, %fl₀, %fl₁, %hp, H₀, H₁⟩
        iexists vl₀, vl₁, hv₀, hv₁, fb₀, fb₁, fl₀, fl₁; isplitl []; · ipureintro; exact hp
        iframe H₀; iapply (ih₁ hvl hup) $$ H₁

end IrisHoleAndValCongr

private theorem findSharedLoan?_eq_none_of_contains_false_lift {v : Val} {ℓ : Loan}
    (h : v.containsLoanShr ℓ = Bool.false) : v.findSharedLoan? ℓ = none :=
  Val.findSharedLoan?_eq_none_iff.mpr (Val.countLoanShr_eq_zero_of_containsLoanShr_false h)

private theorem containsLoanShr_false_of_findSharedLoan?_eq_none_lift {v : Val} {ℓ : Loan}
    (h : v.findSharedLoan? ℓ = none) : v.containsLoanShr ℓ = Bool.false := by
  induction v with
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | symB _ _ | ignored _ => rfl
  | left _ _ ih | right _ _ ih | borrowMut _ _ ih => exact ih h
  | loanShr ℓ₀ v₀ ih =>
    simp only [Val.findSharedLoan?] at h; split at h
    · cases h
    · rename_i hne
      simp only [Val.containsLoanShr, ih h, Bool.or_false, beq_eq_false_iff_ne]
      exact fun heq => hne (by simp [heq])
  | pair v₀ v₁ ih₀ ih₁ =>
    simp only [Val.findSharedLoan?] at h
    cases h₀ : v₀.findSharedLoan? ℓ with
    | some _ => rw [h₀] at h; cases h
    | none => rw [h₀] at h; simp [Val.containsLoanShr, ih₀ h₀, ih₁ h]

private theorem val_findSharedLoan?_of_update_no_loanShr_lift {v_r v_r' u w w_s : Val} {vh : ValHole} {ℓ' : Loan}
    (hvl : v_r.lookup vh = some u) (hvu : v_r.update vh w = some v_r')
    (hcu : u.containsLoanShr ℓ' = Bool.false) (hcw : w.containsLoanShr ℓ' = Bool.false)
    (hf : v_r.findSharedLoan? ℓ' = some w_s) :
    v_r'.findSharedLoan? ℓ' = some w_s ∨
      ∃ vh' w_s', w_s.lookup vh' = some u ∧ w_s.update vh' w = some w_s' ∧
        v_r'.findSharedLoan? ℓ' = some w_s' := by
  induction v_r generalizing vh v_r' with
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | symB _ _ | ignored _ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, _, rfl⟩
    · cases hvl; cases hvu; rw [findSharedLoan?_eq_none_of_contains_false_lift hcu] at hf; cases hf
    · rw [Val.lookup_prepend] at hvl; cases δ₀ <;> cases hvl
  | left z _ ih | right z _ ih | borrowMut _ z ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · cases hvl; cases hvu; rw [findSharedLoan?_eq_none_of_contains_false_lift hcu] at hf; cases hf
    · rw [Val.lookup_prepend] at hvl; rw [Val.update_prepend] at hvu
      cases δ₀ <;> simp only [Val.lookup, Option.map_eq_some_iff] at hvl hvu <;> try contradiction
      all_goals rcases hvu with ⟨z', hup, rfl⟩; exact ih (v_r' := z') hvl hup hf
  | loanShr ℓ₀ z₀ ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · cases hvl; cases hvu; rw [findSharedLoan?_eq_none_of_contains_false_lift hcu] at hf; cases hf
    · rw [Val.lookup_prepend] at hvl; rw [Val.update_prepend] at hvu
      cases δ₀ <;> simp only [Val.lookup, Option.map_eq_some_iff] at hvl hvu <;> try contradiction
      rcases hvu with ⟨z', hup, rfl⟩
      simp only [Val.findSharedLoan?] at hf ⊢
      split at hf
      · rename_i hbeq; cases hf
        exact .inr ⟨vh', z', hvl, hup, by simp [hbeq]⟩
      · rename_i hbeq
        rcases ih hvl hup hf with heq | ⟨vh'', w_s', hl', hu', hf'⟩
        · exact .inl (by simp [hbeq, heq])
        · exact .inr ⟨vh'', w_s', hl', hu', by simp [hbeq, hf']⟩
  | pair z₀ z₁ ih₀ ih₁ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · cases hvl; cases hvu; rw [findSharedLoan?_eq_none_of_contains_false_lift hcu] at hf; cases hf
    · rw [Val.lookup_prepend] at hvl; rw [Val.update_prepend] at hvu
      cases δ₀ <;> simp only [Val.lookup, Option.map_eq_some_iff] at hvl hvu <;> try contradiction
      · rcases hvu with ⟨z₀', hup, rfl⟩
        simp only [Val.findSharedLoan?] at hf ⊢
        cases hz₀ : z₀.findSharedLoan? ℓ' with
        | some w₀ =>
          rw [hz₀] at hf; cases hf
          rcases ih₀ hvl hup hz₀ with heq | ⟨vh'', w_s', hl', hu', hf'⟩
          · exact .inl (by simp [heq])
          · exact .inr ⟨vh'', w_s', hl', hu', by simp [hf']⟩
        | none =>
          rw [hz₀] at hf
          have hz₀' : z₀'.findSharedLoan? ℓ' = none := by
            refine findSharedLoan?_eq_none_of_contains_false_lift ?_
            cases hc : z₀'.containsLoanShr ℓ' with
            | false => rfl
            | true =>
              rcases containsLoanShr_of_val_update hup hc with hc₀ | hcw'
              · rw [containsLoanShr_false_of_findSharedLoan?_eq_none_lift hz₀] at hc₀; cases hc₀
              · rw [hcw] at hcw'; cases hcw'
          exact .inl (by simp [hz₀', hf])
      · rcases hvu with ⟨z₁', hup, rfl⟩
        simp only [Val.findSharedLoan?] at hf ⊢
        cases hz₀ : z₀.findSharedLoan? ℓ' with
        | some w₀ => rw [hz₀] at hf; cases hf; exact .inl rfl
        | none =>
          rw [hz₀] at hf
          rcases ih₁ hvl hup hf with heq | ⟨vh'', w_s', hl', hu', hf'⟩
          · exact .inl (by simp [heq])
          · exact .inr ⟨vh'', w_s', hl', hu', by simp [hf']⟩

private theorem state_findSharedLoanVal?_of_update_no_loanShr_lift
    {Ω Ω' : State} {h : Hole} {u w : Val}
    (hu : Ω.UniqueLoanShr) (hu' : Ω'.UniqueLoanShr)
    (hna : h.insideAbs = Bool.false) (hlook : Ω.lookup h = some u) (hupd : Ω.update h w = some Ω')
    (hcu : ∀ ℓ', u.containsLoanShr ℓ' = Bool.false) (hcw : ∀ ℓ', w.containsLoanShr ℓ' = Bool.false) :
    ∀ ℓ' w_s, Ω.findSharedLoanVal? ℓ' = some w_s →
      Ω'.findSharedLoanVal? ℓ' = some w_s ∨
        ∃ vh' w_s', w_s.lookup vh' = some u ∧ w_s.update vh' w = some w_s' ∧
          Ω'.findSharedLoanVal? ℓ' = some w_s' := by
  obtain ⟨id, v_r, v_r', _, hget, hvl, hvu, rfl⟩ := id_lookup_update_of_insideAbs_false hna hlook hupd
  intro ℓ' w_s hfw
  rw [State.findSharedLoanVal?_eq_some_iff (hu ℓ')] at hfw
  rcases hfw with ⟨id₀, z₀, hg₀, hfz⟩ | ⟨A₀, hA₀, z₀, hz₀, hfz⟩
  · by_cases hid : id₀ = id
    · subst hid; rw [hg₀] at hget; cases hget
      rcases val_findSharedLoan?_of_update_no_loanShr_lift hvl hvu (hcu ℓ') (hcw ℓ') hfz with
        heq | ⟨vh', w_s', hl'', hu'', hf''⟩
      · exact .inl ((State.findSharedLoanVal?_eq_some_iff (hu' ℓ')).mpr
          (.inl ⟨id₀, v_r', State.set_self Ω id₀ v_r', heq⟩))
      · exact .inr ⟨vh', w_s', hl'', hu'', (State.findSharedLoanVal?_eq_some_iff (hu' ℓ')).mpr
          (.inl ⟨id₀, v_r', State.set_self Ω id₀ v_r', hf''⟩)⟩
    · exact .inl ((State.findSharedLoanVal?_eq_some_iff (hu' ℓ')).mpr
        (.inl ⟨id₀, z₀, by rw [State.set_ne Ω v_r' hid]; exact hg₀, hfz⟩))
  · exact .inl ((State.findSharedLoanVal?_eq_some_iff (hu' ℓ')).mpr (.inr ⟨A₀, hA₀, z₀, hz₀, hfz⟩))

private theorem val_containsLoanShr_of_update_lift {v_r v_r' u w : Val} {vh : ValHole} {ℓ : Loan}
    (hvl : v_r.lookup vh = some u) (hvu : v_r.update vh w = some v_r')
    (hw : w.containsLoanShr ℓ = u.containsLoanShr ℓ) :
    v_r'.containsLoanShr ℓ = v_r.containsLoanShr ℓ := by
  induction v_r generalizing vh v_r' with
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | symB _ _ | ignored _ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, _, rfl⟩
    · cases hvl; cases hvu; exact hw
    · rw [Val.lookup_prepend] at hvl; cases δ₀ <;> cases hvl
  | left z _ ih | right z _ ih | borrowMut _ z ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · cases hvl; cases hvu; exact hw
    · rw [Val.lookup_prepend] at hvl; rw [Val.update_prepend] at hvu
      cases δ₀ <;> simp only [Val.lookup, Option.map_eq_some_iff] at hvl hvu <;> try contradiction
      rcases hvu with ⟨z', hup, rfl⟩; simpa [Val.containsLoanShr] using ih hvl hup
  | loanShr ℓ' z ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · cases hvl; cases hvu; exact hw
    · rw [Val.lookup_prepend] at hvl; rw [Val.update_prepend] at hvu
      cases δ₀ <;> simp only [Val.lookup, Option.map_eq_some_iff] at hvl hvu <;> try contradiction
      rcases hvu with ⟨z', hup, rfl⟩; simp [Val.containsLoanShr, ih hvl hup]
  | pair z₀ z₁ ih₀ ih₁ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · cases hvl; cases hvu; exact hw
    · rw [Val.lookup_prepend] at hvl; rw [Val.update_prepend] at hvu
      cases δ₀ <;> simp only [Val.lookup, Option.map_eq_some_iff] at hvl hvu <;> try contradiction
      · rcases hvu with ⟨z₀', hup, rfl⟩; simp [Val.containsLoanShr, ih₀ hvl hup]
      · rcases hvu with ⟨z₁', hup, rfl⟩; simp [Val.containsLoanShr, ih₁ hvl hup]

private def FindSharedLoanCompatLift2 (ρ : DataEnv) (Ω_l Ω_r : State) : Prop :=
  (∀ ℓ_out v_out ℓ_in, Ω_l.findSharedLoanVal? ℓ_out = some v_out →
    v_out.containsLoanShr ℓ_in = Bool.true →
    ∃ v_out', Ω_r.findSharedLoanVal? ℓ_out = some v_out' ∧ v_out'.containsLoanShr ℓ_in = Bool.true) ∧
  (∀ ℓ_out v_out' ℓ_in, Ω_r.findSharedLoanVal? ℓ_out = some v_out' →
    v_out'.containsLoanShr ℓ_in = Bool.true →
    ∃ v_out, Ω_l.findSharedLoanVal? ℓ_out = some v_out ∧ v_out.containsLoanShr ℓ_in = Bool.true) ∧
  (∀ ℓ v_shr', Ω_r.findSharedLoanVal? ℓ = some v_shr' →
    ∃ v_shr, Ω_l.findSharedLoanVal? ℓ = some v_shr ∧
      ∀ {L S S_sym u_pl hv_s}, ValMatchesLLBCShr L S ρ v_shr u_pl hv_s S_sym →
        ValMatchesLLBCShr L S ρ v_shr' u_pl hv_s S_sym)

private theorem FindSharedLoanCompatLift2.of_bi_steps {ρ : DataEnv} {Ω_l Ω_r : State} {u w : Val}
    (hcu : ∀ ℓ', u.containsLoanShr ℓ' = Bool.false) (hcw : ∀ ℓ', w.containsLoanShr ℓ' = Bool.false)
    (hmv : ∀ {L S S_sym vh' u_pl hv_s z z'},
      z.lookup vh' = some u → z.update vh' w = some z' →
      ValMatchesLLBCShr L S ρ z u_pl hv_s S_sym → ValMatchesLLBCShr L S ρ z' u_pl hv_s S_sym)
    (hstep : ∀ ℓ' w_s, Ω_l.findSharedLoanVal? ℓ' = some w_s →
      Ω_r.findSharedLoanVal? ℓ' = some w_s ∨
        ∃ vh' w_s', w_s.lookup vh' = some u ∧ w_s.update vh' w = some w_s' ∧
          Ω_r.findSharedLoanVal? ℓ' = some w_s')
    (hrstep : ∀ ℓ' w_s', Ω_r.findSharedLoanVal? ℓ' = some w_s' →
      Ω_l.findSharedLoanVal? ℓ' = some w_s' ∨
        ∃ vh' w_s, w_s'.lookup vh' = some w ∧ w_s'.update vh' u = some w_s ∧
          Ω_l.findSharedLoanVal? ℓ' = some w_s) :
    FindSharedLoanCompatLift2 ρ Ω_l Ω_r := by
  refine ⟨fun ℓ_out v_out ℓ_in hf hcs => ?_, fun ℓ_out v_out' ℓ_in hf hcs => ?_, fun ℓ v_shr' hf => ?_⟩
  · rcases hstep ℓ_out v_out hf with hfw' | ⟨vh', v_out', _, hu', hfw'⟩
    · exact ⟨v_out, hfw', hcs⟩
    · refine ⟨v_out', hfw', ?_⟩
      cases hc : v_out'.containsLoanShr ℓ_in with
      | true => rfl
      | false =>
        have hvu_rev : v_out'.update vh' u = some v_out := by
          rw [Val.update_idem hu', Val.update_self_of_lookup ‹_›]
        rcases containsLoanShr_of_val_update hvu_rev hcs with h0 | h1
        · rw [hc] at h0; cases h0
        · rw [hcu ℓ_in] at h1; cases h1
  · rcases hrstep ℓ_out v_out' hf with hfw | ⟨vh', v_out, _, hu, hfw⟩
    · exact ⟨v_out', hfw, hcs⟩
    · refine ⟨v_out, hfw, ?_⟩
      cases hc : v_out.containsLoanShr ℓ_in with
      | true => rfl
      | false =>
        have hvu_rev : v_out.update vh' w = some v_out' := by
          rw [Val.update_idem hu, Val.update_self_of_lookup ‹_›]
        rcases containsLoanShr_of_val_update hvu_rev hcs with h0 | h1
        · rw [hc] at h0; cases h0
        · rw [hcw ℓ_in] at h1; cases h1
  · rcases hrstep ℓ v_shr' hf with hfw | ⟨vh', v_shr, hl, hu, hfw⟩
    · exact ⟨v_shr', hfw, id⟩
    · have hvu_rev : v_shr.update vh' w = some v_shr' := by
        rw [Val.update_idem hu, Val.update_self_of_lookup hl]
      exact ⟨v_shr, hfw, fun hm => hmv (Val.lookup_of_update hu) hvu_rev hm⟩

private theorem evalVal_not_lookup_bot_lift {Ω : State} {ρ : DataEnv} {w_s : Val} {vh : ValHole} {τ : Ty}
    {hv : DataVal} (hlk : w_s.lookup vh = some (.bot τ)) (hev : EvalValData Ω ρ w_s (some hv)) :
    False := by
  suffices h : ∀ hv?, EvalValData Ω ρ w_s hv? → ∀ {hv}, hv? = some hv → w_s.lookup vh = some (.bot τ) → False from
    h (some hv) hev rfl hlk
  clear hev hlk hv
  intro hv? hev
  induction hev generalizing vh with
  | lit _ | rawPtr _ _ _ | sym _ _ | symB _ _ | borrowShr _ _ _ | borrowRes _ _ _ =>
    intro _ _ hlk
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, _, rfl⟩
    · cases hlk
    · rw [Val.lookup_prepend] at hlk; cases δ₀ <;> cases hlk
  | bot _ | loanMut _ _ | ignored _ => intro _ heq; cases heq
  | @left z _ hv₀? _ ih | @right z _ hv₀? _ ih =>
    intro _ heq hlk
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · cases hlk
    · rw [Val.lookup_prepend] at hlk
      cases δ₀ <;> simp only [Val.lookup] at hlk <;> try contradiction
      cases hv₀? <;> cases heq; exact ih rfl hlk
  | borrowMut _ _ ih | loanShr _ _ ih =>
    intro _ heq hlk
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · cases hlk
    · rw [Val.lookup_prepend] at hlk
      cases δ₀ <;> simp only [Val.lookup] at hlk <;> try contradiction
      exact ih heq hlk
  | @pair z₀ z₁ hv₀? hv₁? _ _ ih₀ ih₁ =>
    intro _ heq hlk
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · cases hlk
    · rw [Val.lookup_prepend] at hlk
      cases δ₀ <;> simp only [Val.lookup] at hlk <;> try contradiction
      · cases hv₀? <;> cases hv₁? <;> simp [pairDataOpt] at heq; exact ih₀ rfl hlk
      · cases hv₀? <;> cases hv₁? <;> simp [pairDataOpt] at heq; exact ih₁ rfl hlk

private theorem evalVal_congr_update_borrow_lift {Ω_l Ω_r : State} {ρ : DataEnv}
    {ℓ : Loan} {τ₁ τ₂ : Ty} {u w : Val}
    (huw : (u = .borrowShr ℓ τ₁ ∧ w = .borrowShr ℓ τ₂) ∨ (u = .borrowRes ℓ τ₁ ∧ w = .borrowRes ℓ τ₂))
    (hstep : ∀ ℓ' w_s, Ω_l.findSharedLoanVal? ℓ' = some w_s →
      Ω_r.findSharedLoanVal? ℓ' = some w_s ∨
        ∃ vh' w_s', w_s.lookup vh' = some u ∧ w_s.update vh' w = some w_s' ∧
          Ω_r.findSharedLoanVal? ℓ' = some w_s')
    {z : Val} {hv? : Option DataVal} (hev : EvalValData Ω_l ρ z hv?) :
    EvalValData Ω_r ρ z hv? ∧
      (∀ vh' z', z.lookup vh' = some u → z.update vh' w = some z' → EvalValData Ω_r ρ z' hv?) := by
  have hnot_eq : ∀ {x : Val}, (∃ l, x = .lit l) ∨ (∃ σ τ, x = .sym σ τ) ∨ (∃ σ τ, x = .symB σ τ) ∨
      (∃ τ, x = .bot τ) ∨ (∃ ℓ τ, x = .loanMut ℓ τ) ∨ (∃ τ, x = .ignored τ) → x ≠ u := by
    intro x hx rfl
    rcases huw with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;>
      rcases hx with ⟨_, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, h⟩ | ⟨_, _, h⟩ | ⟨_, h⟩ <;> cases h
  induction hev with
  | lit l =>
    refine ⟨.lit l, fun vh' z' hl hu => ?_⟩
    rcases Hole.ValHole.cases_head vh' with rfl | ⟨δ₀, _, rfl⟩
    · cases hl; exact False.elim (hnot_eq (.inl ⟨l, rfl⟩) rfl)
    · rw [Val.lookup_prepend] at hl; cases δ₀ <;> cases hl
  | rawPtr bi off τ =>
    refine ⟨.rawPtr bi off τ, fun vh' z' hl hu => ?_⟩
    rcases Hole.ValHole.cases_head vh' with rfl | ⟨δ₀, _, rfl⟩
    · cases hl; rcases huw with ⟨h, _⟩ | ⟨h, _⟩ <;> cases h
    · rw [Val.lookup_prepend] at hl; cases δ₀ <;> cases hl
  | sym σ τ =>
    refine ⟨.sym σ τ, fun vh' z' hl hu => ?_⟩
    rcases Hole.ValHole.cases_head vh' with rfl | ⟨δ₀, _, rfl⟩
    · cases hl; exact False.elim (hnot_eq (.inr (.inl ⟨σ, τ, rfl⟩)) rfl)
    · rw [Val.lookup_prepend] at hl; cases δ₀ <;> cases hl
  | symB σ τ =>
    refine ⟨.symB σ τ, fun vh' z' hl hu => ?_⟩
    rcases Hole.ValHole.cases_head vh' with rfl | ⟨δ₀, _, rfl⟩
    · cases hl; exact False.elim (hnot_eq (.inr (.inr (.inl ⟨σ, τ, rfl⟩))) rfl)
    · rw [Val.lookup_prepend] at hl; cases δ₀ <;> cases hl
  | bot τ =>
    refine ⟨.bot τ, fun vh' z' hl hu => ?_⟩
    rcases Hole.ValHole.cases_head vh' with rfl | ⟨δ₀, _, rfl⟩
    · cases hl; exact False.elim (hnot_eq (.inr (.inr (.inr (.inl ⟨τ, rfl⟩)))) rfl)
    · rw [Val.lookup_prepend] at hl; cases δ₀ <;> cases hl
  | loanMut ℓ' τ' =>
    refine ⟨.loanMut ℓ' τ', fun vh' z' hl hu => ?_⟩
    rcases Hole.ValHole.cases_head vh' with rfl | ⟨δ₀, _, rfl⟩
    · cases hl; exact False.elim (hnot_eq (.inr (.inr (.inr (.inr (.inl ⟨ℓ', τ', rfl⟩))))) rfl)
    · rw [Val.lookup_prepend] at hl; cases δ₀ <;> cases hl
  | ignored τ' =>
    refine ⟨.ignored τ', fun vh' z' hl hu => ?_⟩
    rcases Hole.ValHole.cases_head vh' with rfl | ⟨δ₀, _, rfl⟩
    · cases hl; exact False.elim (hnot_eq (.inr (.inr (.inr (.inr (.inr ⟨τ', rfl⟩))))) rfl)
    · rw [Val.lookup_prepend] at hl; cases δ₀ <;> cases hl
  | @pair z₀ z₁ _ _ _ _ ih₀ ih₁ =>
    refine ⟨.pair ih₀.1 ih₁.1, fun vh' z' hl hu => ?_⟩
    rcases Hole.ValHole.cases_head vh' with rfl | ⟨δ₀, vh'', rfl⟩
    · cases hl; rcases huw with ⟨h, _⟩ | ⟨h, _⟩ <;> cases h
    · rw [Val.lookup_prepend] at hl; rw [Val.update_prepend] at hu
      cases δ₀ <;> simp only [Val.lookup, Option.map_eq_some_iff] at hl hu <;> try contradiction
      · rcases hu with ⟨z₀', hup, rfl⟩; exact .pair (ih₀.2 vh'' z₀' hl hup) ih₁.1
      · rcases hu with ⟨z₁', hup, rfl⟩; exact .pair ih₀.1 (ih₁.2 vh'' z₁' hl hup)
  | left τ' _ ih =>
    refine ⟨.left τ' ih.1, fun vh' z' hl hu => ?_⟩
    rcases Hole.ValHole.cases_head vh' with rfl | ⟨δ₀, vh'', rfl⟩
    · cases hl; rcases huw with ⟨h, _⟩ | ⟨h, _⟩ <;> cases h
    · rw [Val.lookup_prepend] at hl; rw [Val.update_prepend] at hu
      cases δ₀ <;> simp only [Val.lookup, Option.map_eq_some_iff] at hl hu <;> try contradiction
      rcases hu with ⟨z₀', hup, rfl⟩; exact .left τ' (ih.2 vh'' z₀' hl hup)
  | right τ' _ ih =>
    refine ⟨.right τ' ih.1, fun vh' z' hl hu => ?_⟩
    rcases Hole.ValHole.cases_head vh' with rfl | ⟨δ₀, vh'', rfl⟩
    · cases hl; rcases huw with ⟨h, _⟩ | ⟨h, _⟩ <;> cases h
    · rw [Val.lookup_prepend] at hl; rw [Val.update_prepend] at hu
      cases δ₀ <;> simp only [Val.lookup, Option.map_eq_some_iff] at hl hu <;> try contradiction
      rcases hu with ⟨z₀', hup, rfl⟩; exact .right τ' (ih.2 vh'' z₀' hl hup)
  | borrowMut ℓ' _ ih =>
    refine ⟨.borrowMut ℓ' ih.1, fun vh' z' hl hu => ?_⟩
    rcases Hole.ValHole.cases_head vh' with rfl | ⟨δ₀, vh'', rfl⟩
    · cases hl; rcases huw with ⟨h, _⟩ | ⟨h, _⟩ <;> cases h
    · rw [Val.lookup_prepend] at hl; rw [Val.update_prepend] at hu
      cases δ₀ <;> simp only [Val.lookup, Option.map_eq_some_iff] at hl hu <;> try contradiction
      rcases hu with ⟨z₀', hup, rfl⟩; exact .borrowMut ℓ' (ih.2 vh'' z₀' hl hup)
  | loanShr ℓ' _ ih =>
    refine ⟨.loanShr ℓ' ih.1, fun vh' z' hl hu => ?_⟩
    rcases Hole.ValHole.cases_head vh' with rfl | ⟨δ₀, vh'', rfl⟩
    · cases hl; rcases huw with ⟨h, _⟩ | ⟨h, _⟩ <;> cases h
    · rw [Val.lookup_prepend] at hl; rw [Val.update_prepend] at hu
      cases δ₀ <;> simp only [Val.lookup, Option.map_eq_some_iff] at hl hu <;> try contradiction
      rcases hu with ⟨z₀', hup, rfl⟩; exact .loanShr ℓ' (ih.2 vh'' z₀' hl hup)
  | @borrowShr ℓ' τ' w_s hv'? hfw hew ih =>
    have hev' : EvalVal Ω_r ρ (.borrowShr ℓ' τ') hv'? := by
      rcases hstep ℓ' w_s hfw with hfw' | ⟨vh'', w_s', hl', hu', hfw'⟩
      · exact .borrowShr τ' hfw' ih.1
      · exact .borrowShr τ' hfw' (ih.2 vh'' w_s' hl' hu')
    refine ⟨hev', fun vh' z' hl hu => ?_⟩
    rcases Hole.ValHole.cases_head vh' with rfl | ⟨δ₀, _, rfl⟩
    · cases hl; cases hu
      rcases huw with ⟨⟨_, rfl⟩, rfl⟩ | ⟨h, _⟩
      · rcases hstep ℓ w_s hfw with hfw' | ⟨vh'', w_s', hl', hu', hfw'⟩
        · exact .borrowShr τ₂ hfw' ih.1
        · exact .borrowShr τ₂ hfw' (ih.2 vh'' w_s' hl' hu')
      · cases h
    · rw [Val.lookup_prepend] at hl; cases δ₀ <;> cases hl
  | @borrowRes ℓ' τ' w_s hv'? hfw hew ih =>
    have hev' : EvalVal Ω_r ρ (.borrowRes ℓ' τ') hv'? := by
      rcases hstep ℓ' w_s hfw with hfw' | ⟨vh'', w_s', hl', hu', hfw'⟩
      · exact .borrowRes τ' hfw' ih.1
      · exact .borrowRes τ' hfw' (ih.2 vh'' w_s' hl' hu')
    refine ⟨hev', fun vh' z' hl hu => ?_⟩
    rcases Hole.ValHole.cases_head vh' with rfl | ⟨δ₀, _, rfl⟩
    · cases hl; cases hu
      rcases huw with ⟨h, _⟩ | ⟨⟨_, rfl⟩, rfl⟩
      · cases h
      · rcases hstep ℓ w_s hfw with hfw' | ⟨vh'', w_s', hl', hu', hfw'⟩
        · exact .borrowRes τ₂ hfw' ih.1
        · exact .borrowRes τ₂ hfw' (ih.2 vh'' w_s' hl' hu')
    · rw [Val.lookup_prepend] at hl; cases δ₀ <;> cases hl

private theorem agree_of_step_update_borrow_lift {qTargets : FracMap} {Ω_l Ω_r : State}
    {ρ : DataEnv} {S : ShrCtx} {ℓ : Loan} {τ₁ τ₂ : Ty} {u w : Val}
    (huw : (u = .borrowShr ℓ τ₁ ∧ w = .borrowShr ℓ τ₂) ∨ (u = .borrowRes ℓ τ₁ ∧ w = .borrowRes ℓ τ₂))
    (hstep : ∀ ℓ' w_s, Ω_l.findSharedLoanVal? ℓ' = some w_s →
      Ω_r.findSharedLoanVal? ℓ' = some w_s ∨
        ∃ vh' w_s', w_s.lookup vh' = some u ∧ w_s.update vh' w = some w_s' ∧
          Ω_r.findSharedLoanVal? ℓ' = some w_s')
    (hagree : ShrCtxLocalEvalAgree qTargets Ω_l ρ S) : ShrCtxLocalEvalAgree qTargets Ω_r ρ S := by
  intro ℓ' u_pl hv_s hq hS
  obtain ⟨w_s, hfw, hew⟩ := hagree ℓ' u_pl hv_s hq hS
  have hc := evalVal_congr_update_borrow_lift huw hstep hew
  rcases hstep ℓ' w_s hfw with hfw' | ⟨vh', w_s', hl', hu', hfw'⟩
  · exact ⟨w_s, hfw', hc.1⟩
  · exact ⟨w_s', hfw', hc.2 vh' w_s' hl' hu'⟩

/-! ### Generic Hole Congruence, `botCongr`, `borrowCongr`, `anonValue`, & `freshSharedBorrow` -/

private theorem val_activeLoanMutTys_of_update_lift {v_r v_r' u w : Val} {vh : ValHole}
    (hvl : v_r.lookup vh = some u) (hvu : v_r.update vh w = some v_r')
    (hw : activeLoanMutTys w = activeLoanMutTys u) :
    activeLoanMutTys v_r' = activeLoanMutTys v_r := by
  induction v_r generalizing vh v_r' with
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | symB _ _ | ignored _ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, _, rfl⟩
    · cases hvl; cases hvu; exact hw
    · rw [Val.lookup_prepend] at hvl; cases δ₀ <;> cases hvl
  | left z _ ih | right z _ ih | borrowMut _ z ih | loanShr _ z ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · cases hvl; cases hvu; exact hw
    · rw [Val.lookup_prepend] at hvl; rw [Val.update_prepend] at hvu
      cases δ₀ <;> simp only [Val.lookup, Option.map_eq_some_iff] at hvl hvu <;> try contradiction
      all_goals rcases hvu with ⟨z', hup, rfl⟩; simpa [activeLoanMutTys] using ih hvl hup
  | pair z₀ z₁ ih₀ ih₁ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · cases hvl; cases hvu; exact hw
    · rw [Val.lookup_prepend] at hvl; rw [Val.update_prepend] at hvu
      cases δ₀ <;> simp only [Val.lookup, Option.map_eq_some_iff] at hvl hvu <;> try contradiction
      · rcases hvu with ⟨z₀', hup, rfl⟩; simp [activeLoanMutTys, ih₀ hvl hup]
      · rcases hvu with ⟨z₁', hup, rfl⟩; simp [activeLoanMutTys, ih₁ hvl hup]

private theorem val_containsLoanShr_of_lookup_lift {v u : Val} {vh : ValHole} {ℓ : Loan}
    (hvl : v.lookup vh = some u) (hc : u.containsLoanShr ℓ = Bool.true) :
    v.containsLoanShr ℓ = Bool.true := by
  induction v generalizing vh with
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | symB _ _ | ignored _ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, _, rfl⟩
    · cases hvl; exact hc
    · rw [Val.lookup_prepend] at hvl; cases δ₀ <;> cases hvl
  | left z _ ih | right z _ ih | borrowMut _ z ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · cases hvl; exact hc
    · rw [Val.lookup_prepend] at hvl
      cases δ₀ <;> simp only [Val.lookup] at hvl <;> try contradiction
      exact ih hvl
  | loanShr ℓ₀ z ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · cases hvl; exact hc
    · rw [Val.lookup_prepend] at hvl
      cases δ₀ <;> simp only [Val.lookup] at hvl <;> try contradiction
      simp [Val.containsLoanShr, ih hvl]
  | pair z₀ z₁ ih₀ ih₁ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · cases hvl; exact hc
    · rw [Val.lookup_prepend] at hvl
      cases δ₀ <;> simp only [Val.lookup] at hvl <;> try contradiction
      · simp [Val.containsLoanShr, ih₀ hvl]
      · simp [Val.containsLoanShr, ih₁ hvl]

private theorem val_containsTopBorrowShrRes_of_update_lift {v_r v_r' u w : Val} {vh : ValHole} {ℓ : Loan}
    (hvl : v_r.lookup vh = some u) (hvu : v_r.update vh w = some v_r')
    (heq : w.containsTopBorrowShrRes ℓ = u.containsTopBorrowShrRes ℓ) :
    v_r'.containsTopBorrowShrRes ℓ = v_r.containsTopBorrowShrRes ℓ := by
  induction v_r generalizing vh v_r' with
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | symB _ _ | ignored _ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, _, rfl⟩
    · cases hvl; cases hvu; exact heq
    · rw [Val.lookup_prepend] at hvl; cases δ₀ <;> cases hvl
  | left z _ ih | right z _ ih | borrowMut _ z ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · cases hvl; cases hvu; exact heq
    · rw [Val.lookup_prepend] at hvl; rw [Val.update_prepend] at hvu
      cases δ₀ <;> simp only [Val.lookup, Option.map_eq_some_iff] at hvl hvu <;> try contradiction
      all_goals rcases hvu with ⟨z', hup, rfl⟩; simpa [Val.containsTopBorrowShrRes] using ih hvl hup
  | loanShr _ z =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · cases hvl; cases hvu; exact heq
    · rw [Val.lookup_prepend] at hvl; rw [Val.update_prepend] at hvu
      cases δ₀ <;> simp only [Val.lookup, Option.map_eq_some_iff] at hvl hvu <;> try contradiction
      rcases hvu with ⟨z', _, rfl⟩; rfl
  | pair z₀ z₁ ih₀ ih₁ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · cases hvl; cases hvu; exact heq
    · rw [Val.lookup_prepend] at hvl; rw [Val.update_prepend] at hvu
      cases δ₀ <;> simp only [Val.lookup, Option.map_eq_some_iff] at hvl hvu <;> try contradiction
      · rcases hvu with ⟨z', hup, rfl⟩; simp [Val.containsTopBorrowShrRes, ih₀ hvl hup]
      · rcases hvu with ⟨z', hup, rfl⟩; simp [Val.containsTopBorrowShrRes, ih₁ hvl hup]

section NestedHoleAndEnvLifting

variable {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
  {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]

private theorem stateRel_nonAbs_val_congr_nested_sound
    {γt : LLBC.ThreadId} {M : CoPset}
    {bMap : Var → Option PL.BlockId} {qTargets : FracMap}
    {L_ext : Loan → Option LLBC.Loan} {S_ext : ShrCtx} {ctx : NestedResCtx GF}
    {Ω_l Ω_r : State} {ρ : SemEnv Eff} {h : Hole} {u w : Val}
    (_hwf : NestedReorgBaseWF Ω_l ρ) (hlook : Ω_l.lookup h = some u) (hupd : Ω_l.update h w = some Ω_r)
    (hwf' : NestedReorgBaseWF Ω_r ρ)
    (hnotInBor : h.insideAbs = Bool.true → valHoleHasBorrowMut (holeToValHole h) = Bool.false)
    (hnobm : valHasNoBorrowMutAndLoans w = valHasNoBorrowMutAndLoans u)
    (hbot : w.isBot = u.isBot)
    (hbm_eq : activeBorrowMutTys w = activeBorrowMutTys u)
    (hlm_eq : activeLoanMutTys w = activeLoanMutTys u)
    (hcbor : ∀ ℓ, w.containsBorrowShrRes ℓ = u.containsBorrowShrRes ℓ)
    (hcborTop : ∀ ℓ, w.containsTopBorrowShrRes ℓ = u.containsTopBorrowShrRes ℓ)
    (hclshr : ∀ ℓ, w.containsLoanShr ℓ = u.containsLoanShr ℓ)
    (hclmut : ∀ ℓ, w.containsLoanMut ℓ = u.containsLoanMut ℓ)
    (hloan : ∀ ℓ, w.containsLoan ℓ = u.containsLoan ℓ)
    (hsb_perm_uw : (valAllSymBs w).Perm (valAllSymBs u))
    (hw_nosym : ∀ σ, (∃ B ∈ Ω_l.abs, ∃ τ R, AbsProj.projBorrows σ τ R ∈ B.projs) →
      ¬ Ω_l.containsValsSym σ → w.containsSym σ = Bool.false)
    (hcompat : FindSharedLoanCompatLift2 ρ.vars Ω_l Ω_r)
    (hagree_step : ∀ {S : ShrCtx}, ShrCtxLocalEvalAgree qTargets Ω_l ρ.vars S →
      ShrCtxLocalEvalAgree qTargets Ω_r ρ.vars S)
    (hvlf : ∀ {L : Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx} {fb fl u_llbc hu},
      OwnValLoanFrac (GF := GF) γt L S ρ.vars fb fl u u_llbc hu S_sym ⊢
        OwnValLoanFrac γt L S ρ.vars fb fl w u_llbc hu S_sym)
    (hshr : ∀ {L : Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx} {q a fb fl u_llbc hu},
      OwnShrPayload (GF := GF) γt L S ρ.vars q a fb fl u u_llbc hu S_sym ⊢
        OwnShrPayload γt L S ρ.vars q a fb fl w u_llbc hu S_sym)
    (htrip_abs : ∀ {A : RegionAbs} {idx : Nat} {v_r v_r' : Val},
      A ∈ Ω_l.abs → A.vals[idx]? = some v_r →
      v_r.lookup (holeToValHole h) = some u → v_r.update (holeToValHole h) w = some v_r' →
      ∀ ℓs p ℓ, NestedShrTriple (A.vals.set idx v_r') ℓs p ℓ → NestedShrTriple A.vals ℓs p ℓ)
    {S_sym_ext : SymCtx} :
    OwnStateNestedBaseFrameAt (GF := GF) γt M bMap qTargets L_ext S_ext ctx Ω_l ρ S_sym_ext ⊢
      |={M}=> ⌜NestedReorgBaseWF Ω_r ρ⌝ ∗
        OwnStateNestedBaseFrameAt γt M bMap qTargets L_ext S_ext ctx Ω_r ρ S_sym_ext := by
  cases hins : h.insideAbs
  · obtain ⟨id, v_r, v_r', hna, hget, hvl, hvu, rfl⟩ := id_lookup_update_of_insideAbs_false hins hlook hupd
    have hcs_eq : ∀ ℓ, v_r'.containsLoanShr ℓ = v_r.containsLoanShr ℓ := fun ℓ =>
      val_containsLoanShr_of_update_lift hvl hvu (hclshr ℓ)
    have hbr_eq : ∀ ℓ, v_r'.containsBorrowShrRes ℓ = v_r.containsBorrowShrRes ℓ := fun ℓ =>
      val_containsBorrowShrRes_of_update hvl hvu (hcbor ℓ)
    have hlm_eq' : ∀ ℓ, v_r'.containsLoanMut ℓ = v_r.containsLoanMut ℓ := fun ℓ =>
      val_containsLoanMut_of_update_lift hvl hvu (hclmut ℓ)
    have hloan_eq' : ∀ ℓ, v_r'.containsLoan ℓ = v_r.containsLoan ℓ := fun ℓ =>
      val_containsLoan_of_update_lift hvl hvu (hloan ℓ)
    have hnobm' : valHasNoBorrowMutAndLoans v_r' = valHasNoBorrowMutAndLoans v_r :=
      valHasNoBorrowMutAndLoans_of_update_lift hvl hvu hnobm
    have hbot' : v_r'.isBot = v_r.isBot := val_isBot_eq_of_update hvl hvu hbot
    have hperm_vr : (valAllSymBs v_r').Perm (valAllSymBs v_r) :=
      valAllSymBs_perm_of_update_lift hvl hvu hsb_perm_uw
    have hclshr_st : ∀ ℓ, (Ω_l.set id v_r').containsLoanShr ℓ ↔ Ω_l.containsLoanShr ℓ := by
      intro ℓ; refine ⟨?_, ?_⟩ <;> rintro (⟨id', z', hg', hcz⟩ | hA)
      · by_cases hid' : id' = id
        · subst hid'; rw [State.set_self] at hg'; cases hg'; exact .inl ⟨id', v_r, hget, (hcs_eq ℓ) ▸ hcz⟩
        · rw [State.set_ne _ _ hid'] at hg'; exact .inl ⟨id', z', hg', hcz⟩
      · exact .inr hA
      · by_cases hid' : id' = id
        · subst hid'; rw [hget] at hg'; cases hg'; exact .inl ⟨id', v_r', State.set_self .., (hcs_eq ℓ).symm ▸ hcz⟩
        · exact .inl ⟨id', z', by rw [State.set_ne _ _ hid']; exact hg', hcz⟩
      · exact .inr hA
    have hcbor_st : ∀ ℓ, Ω_l.containsBorrowShrRes ℓ → (Ω_l.set id v_r').containsBorrowShrRes ℓ := by
      rintro ℓ (⟨id', z', hg', hcz⟩ | hA)
      · by_cases hid' : id' = id
        · subst hid'; rw [hget] at hg'; cases hg'; exact .inl ⟨id', v_r', State.set_self .., (hbr_eq ℓ).symm ▸ hcz⟩
        · exact .inl ⟨id', z', by rw [State.set_ne _ _ hid']; exact hg', hcz⟩
      · exact .inr hA
    have hfold_eq : ∀ {fracsEnv : Ident → FracMap},
        foldEnvFrac (Ω_l.set id v_r').env (fun id' => if id' == id then fracsEnv id else fracsEnv id') =
          foldEnvFrac Ω_l.env fracsEnv := by
      intro fracsEnv; dsimp only [State.set]
      rw [foldEnvFrac_set_of_some fracsEnv (fracsEnv id) hget, ← foldEnvFrac_delete fracsEnv hget]
    iintro Hframe
    icases OwnStateNestedBaseFrameAt.destr $$ Hframe with
      ⟨%L, %S, %S_sym, %uMap, %fracsEnv, %loanFracsEnv, %fracsReq, %fracsOut,
        %f_pool, %ls_pool, %edges, %hExt, ⟨%hp, %hedges⟩, Henv, Habs, Hpool, Hsb⟩
    rcases hp with ⟨hnd, hsb_nd, hsb_some, hproj_some, hls, hcov, hpool_res, hshr_e, hshr_a,
      hqt, hS, hval, hagree, hL_ext, hS_ext, hdag⟩
    ihave Hst : OwnStateNested γt M L S S_sym uMap bMap ctx fracsEnv loanFracsEnv fracsReq fracsOut
        f_pool qTargets ls_pool L_ext S_ext Ω_l ρ $$ [Henv Habs Hpool Hsb]
    · dsimp only [OwnStateNested]; iexists edges; isplitl []
      · ipureintro; exact ⟨⟨hnd, hsb_nd, hsb_some, hproj_some, hls, hcov, hpool_res, hshr_e, hshr_a,
          hqt, hS, hval, hagree, hL_ext, hS_ext, hdag⟩, hedges⟩
      iframe Henv Habs Hpool Hsb
    icases (OwnStateNested.focus_id_update_acc hget) $$ Hst with ⟨Hid, Hclose_st⟩
    ihave Hid' : OwnIdEntry (GF := GF) γt L S S_sym ρ.vars uMap bMap
        (fun id' => if id' == id then fracsEnv id else fracsEnv id')
        (fun id' => if id' == id then loanFracsEnv id else loanFracsEnv id') id v_r' $$ [Hid]
    · icases (OwnIdEntry_equiv id v_r).mp $$ Hid with ⟨%v_llbc, %hv, %⟨hvar, hno, hbot_r⟩, Hpt, Hvf⟩
      iapply (OwnIdEntry_equiv id v_r').mpr
      iexists v_llbc, hv
      isplitl []
      · ipureintro; exact ⟨hvar, fun hn => hnobm' ▸ hno hn, fun hb => hbot_r (hbot' ▸ hb)⟩
      iframe Hpt
      simp only [beq_self_eq_true, ↓reduceIte]
      iapply (ownValLoanFrac_congr_at_hole_lift hvlf hshr hvl hvu) $$ Hvf
    ihave Hout : (|={M}=> OwnStateNested γt M L S S_sym uMap bMap ctx
        (fun id' => if id' == id then fracsEnv id else fracsEnv id')
        (fun id' => if id' == id then loanFracsEnv id else loanFracsEnv id')
        fracsReq fracsOut f_pool qTargets ls_pool L_ext S_ext (Ω_l.set id v_r') ρ) $$ [Hclose_st Hid']
    · iapply Hclose_st $$ %v_r' %(fracsEnv id) %(loanFracsEnv id) %uMap %bMap %f_pool %ls_pool
      · ipureintro
        refine ⟨hperm_vr, fun _ _ _ => rfl, fun _ _ _ => rfl, hls, hcov,
          fun ℓ hc => hpool_res ℓ ((hclshr_st ℓ).mp hc),
          fun ℓ ⟨id', z', hg', hcs⟩ => ?_,
          by simp only [hfold_eq]; exact hshr_a,
          fun ℓ q hq => ⟨hcbor_st ℓ (hqt ℓ q hq).1, fun hc => (hqt ℓ q hq).2.1 ((hclshr_st ℓ).mp hc), by
            simp only [hfold_eq]; exact (hqt ℓ q hq).2.2⟩,
          by simp only [hfold_eq]; exact hS,
          fun ℓ v_shr' hf' => ?_,
          hagree_step hagree,
          fun ℓ ℓ_pl hLe => ?_⟩
        · simp only [hfold_eq]
          by_cases hid' : id' = id
          · subst hid'; rw [State.set_self] at hg'; cases hg'; exact hshr_e ℓ ⟨id', v_r, hget, (hcs_eq ℓ) ▸ hcs⟩
          · rw [State.set_ne _ _ hid'] at hg'; exact hshr_e ℓ ⟨id', z', hg', hcs⟩
        · obtain ⟨v_shr, hf, hmv⟩ := hcompat.2.2 ℓ v_shr' hf'
          obtain ⟨u_pl, hv_s, hSℓ, hns_u, hm⟩ := hval ℓ v_shr hf
          exact ⟨u_pl, hv_s, hSℓ, hns_u, hmv hm⟩
        · obtain ⟨hcl, hnshr, hnmut, _⟩ := hL_ext ℓ ℓ_pl hLe
          refine ⟨?_, ?_, ?_⟩
          · rcases hcl with ⟨id', z', hg', hc⟩ | hA
            · by_cases hid' : id' = id
              · subst hid'; rw [hget] at hg'; cases hg'
                exact .inl ⟨id', v_r', State.set_self .., (hloan_eq' ℓ).symm ▸ hc⟩
              · exact .inl ⟨id', z', by rw [State.set_ne _ _ hid']; exact hg', hc⟩
            · exact .inr hA
          · rw [hcs_eq ℓ]; exact Bool.eq_false_iff.mpr fun hc => hnshr (.inl ⟨id, v_r, hget, hc⟩)
          · rw [hlm_eq' ℓ]; exact Bool.eq_false_iff.mpr fun hc => hnmut (.inl ⟨id, v_r, hget, hc⟩)
      · iintro Hp; imodintro; iexact Hp
      · iexact Hid'
    imod Hout with Hout
    imodintro
    isplitl []; · ipureintro; exact hwf'
    dsimp only [OwnStateNestedBaseFrameAt]
    iexists L, S, S_sym, uMap, _, _, fracsReq, fracsOut, f_pool, ls_pool
    isplitl []; · ipureintro; exact extSymCtxPin_of_update_lift hExt hupd hw_nosym
    iexact Hout
  · obtain ⟨aid, idx, A, v_r, v_r', _, hfind, hidx, _, hvl, hvu, rfl⟩ :=
      abs_lookup_update_of_insideAbs_true hins hlook hupd
    have haid : aid = A.absId := (beq_iff_eq.mp (List.find?_some (p := fun B : RegionAbs => B.absId == aid) hfind)).symm
    subst haid
    have hmemA := List.mem_of_find?_eq_some hfind
    have hmut_slot : activeLoanMutTys v_r' = activeLoanMutTys v_r :=
      val_activeLoanMutTys_of_update_lift hvl hvu hlm_eq
    have hbor_slot : activeBorrowMutTys v_r' = activeBorrowMutTys v_r :=
      val_activeBorrowMutTys_of_update_lift (hnotInBor hins) hvl hvu hbm_eq
    iintro Hframe
    ihave Hres := (stateRel_updateAbsVals_agree_nested_sound hfind hwf'
      (list_set_flatMap_eq _ hidx hmut_slot)
      (list_set_flatMap_eq _ hidx hbor_slot)
      (fun ℓ => list_set_any_eq _ hidx (val_containsBorrowShrRes_of_update hvl hvu (hcbor ℓ)))
      (fun ℓ => list_set_any_eq _ hidx (val_containsTopBorrowShrRes_of_update_lift hvl hvu (hcborTop ℓ)))
      (fun ℓ => list_set_any_eq _ hidx (val_containsLoanShr_of_update_lift hvl hvu (hclshr ℓ)))
      (fun ℓ => list_set_any_eq _ hidx (val_containsLoanMut_of_update_lift hvl hvu (hclmut ℓ)))
      (fun ℓ => by
        simp only [RegionAbs.containsLoan, RegionAbs.containsValsLoan, RegionAbs.containsProjsLoan]
        rw [list_set_any_eq _ hidx (val_containsLoan_of_update_lift hvl hvu (hloan ℓ))])
      ⟨hcompat.1, hcompat.2.1, fun ℓ v_shr' hf' => hcompat.2.2 ℓ v_shr' hf'⟩
      hagree_step
      (htrip_abs hmemA hidx hvl hvu)
      (list_set_flatMap_perm valAllSymBs hidx (valAllSymBs_perm_of_update_lift hvl hvu hsb_perm_uw))
      (fun σ ⟨B, hB, τ₀, R, hp⟩ hnv hc => by
        rcases EnvStateITree.containsValsSym_of_update hupd hc with hwc | hΩc
        · exact absurd hwc (by simp [hw_nosym σ ⟨B, hB, τ₀, R, hp⟩ hnv])
        · exact hnv hΩc)) $$ Hframe
    imodintro; iexact Hres

end NestedHoleAndEnvLifting

private theorem state_abs_findSharedLoanVal?_of_update_no_loanShr_lift
    {Ω : State} {A : RegionAbs} {idx : Nat} {v_r v_r' u w : Val} {vh : ValHole}
    (hall : Ω.AllUniqueAbs) (hu : Ω.UniqueLoanShr)
    (hu' : (Ω.updateAbsVals A.absId (A.vals.set idx v_r')).UniqueLoanShr)
    (hA : Ω.findAbs? A.absId = some A) (hidx : A.vals[idx]? = some v_r)
    (hvl : v_r.lookup vh = some u) (hvu : v_r.update vh w = some v_r')
    (hcu : ∀ ℓ', u.containsLoanShr ℓ' = Bool.false) (hcw : ∀ ℓ', w.containsLoanShr ℓ' = Bool.false) :
    ∀ ℓ' w_s, Ω.findSharedLoanVal? ℓ' = some w_s →
      (Ω.updateAbsVals A.absId (A.vals.set idx v_r')).findSharedLoanVal? ℓ' = some w_s ∨
        ∃ vh' w_s', w_s.lookup vh' = some u ∧ w_s.update vh' w = some w_s' ∧
          (Ω.updateAbsVals A.absId (A.vals.set idx v_r')).findSharedLoanVal? ℓ' = some w_s' := by
  intro ℓ' w_s hfw
  have hmemA := List.mem_of_find?_eq_some hA
  rw [State.findSharedLoanVal?_eq_some_iff (hu ℓ')] at hfw
  rcases hfw with ⟨id₀, z₀, hg₀, hfz⟩ | ⟨A₀, hA₀, z₀, hz₀, hfz⟩
  · exact .inl ((State.findSharedLoanVal?_eq_some_iff (hu' ℓ')).mpr (.inl ⟨id₀, z₀, hg₀, hfz⟩))
  · by_cases hBid : A₀.absId = A.absId
    · have hBA : A₀ = A := abs_eq_of_nodup_absId hall hA₀ hmemA hBid
      subst A₀
      let A' : RegionAbs := { A with vals := A.vals.set idx v_r' }
      have hmemA' : A' ∈ (Ω.updateAbsVals A.absId (A.vals.set idx v_r')).abs :=
        List.mem_map.mpr ⟨A, hmemA, by simp [A']⟩
      obtain ⟨j, hj_lt, rfl⟩ := List.mem_iff_getElem.mp hz₀
      by_cases hji : j = idx
      · subst hji
        have hv_eq : A.vals[j] = v_r := by simpa [List.getElem?_eq_getElem hj_lt] using hidx
        rw [hv_eq] at hfz
        have hmem_v' : v_r' ∈ A'.vals := List.mem_of_getElem? (i := j) (by simp [A', hj_lt])
        rcases val_findSharedLoan?_of_update_no_loanShr_lift hvl hvu (hcu ℓ') (hcw ℓ') hfz with
          heq | ⟨vh', w_s', hl'', hu'', hf''⟩
        · exact .inl ((State.findSharedLoanVal?_eq_some_iff (hu' ℓ')).mpr (.inr ⟨A', hmemA', v_r', hmem_v', heq⟩))
        · exact .inr ⟨vh', w_s', hl'', hu'', (State.findSharedLoanVal?_eq_some_iff (hu' ℓ')).mpr
            (.inr ⟨A', hmemA', v_r', hmem_v', hf''⟩)⟩
      · have hmem_z : A.vals[j] ∈ A'.vals := List.mem_of_getElem? (i := j)
          (by simp [A', List.getElem?_set_ne (Ne.symm hji), List.getElem?_eq_getElem hj_lt])
        exact .inl ((State.findSharedLoanVal?_eq_some_iff (hu' ℓ')).mpr (.inr ⟨A', hmemA', A.vals[j], hmem_z, hfz⟩))
    · have hmemA₀ : A₀ ∈ (Ω.updateAbsVals A.absId (A.vals.set idx v_r')).abs :=
        List.mem_map.mpr ⟨A₀, hA₀, by simp [hBid]⟩
      exact .inl ((State.findSharedLoanVal?_eq_some_iff (hu' ℓ')).mpr (.inr ⟨A₀, hmemA₀, z₀, hz₀, hfz⟩))

private theorem state_nonAbs_rev_step_lift {Ω Ω' : State} {h : Hole} {u w : Val}
    (hu : Ω.UniqueLoanShr) (hu' : Ω'.UniqueLoanShr)
    (hna : h.insideAbs = Bool.false) (hlook : Ω.lookup h = some u) (hupd : Ω.update h w = some Ω')
    (hcu : ∀ ℓ', u.containsLoanShr ℓ' = Bool.false) (hcw : ∀ ℓ', w.containsLoanShr ℓ' = Bool.false) :
    ∀ ℓ' w_s', Ω'.findSharedLoanVal? ℓ' = some w_s' →
      Ω.findSharedLoanVal? ℓ' = some w_s' ∨
        ∃ vh' w_s, w_s'.lookup vh' = some w ∧ w_s'.update vh' u = some w_s ∧
          Ω.findSharedLoanVal? ℓ' = some w_s := by
  obtain ⟨id, v_r, v_r', _, hget, hvl, hvu, rfl⟩ := id_lookup_update_of_insideAbs_false hna hlook hupd
  have hvl' : v_r'.lookup (holeToValHole h) = some w := Val.lookup_of_update hvu
  have hvu' : v_r'.update (holeToValHole h) u = some v_r := by rw [Val.update_idem hvu, Val.update_self_of_lookup hvl]
  intro ℓ' w_s' hfw'
  rcases (State.findSharedLoanVal?_eq_some_iff (hu' ℓ')).mp hfw' with ⟨id₀, z₀, hg₀, hfz⟩ | ⟨A₀, hA₀, z₀, hz₀, hfz⟩
  · by_cases hid : id₀ = id
    · subst hid; rw [State.set_self] at hg₀; cases hg₀
      rcases val_findSharedLoan?_of_update_no_loanShr_lift hvl' hvu' (hcw ℓ') (hcu ℓ') hfz with
        heq | ⟨vh', w_s, hl'', hu'', hf''⟩
      · exact .inl ((State.findSharedLoanVal?_eq_some_iff (hu ℓ')).mpr (.inl ⟨id₀, v_r, hget, heq⟩))
      · exact .inr ⟨vh', w_s, hl'', hu'', (State.findSharedLoanVal?_eq_some_iff (hu ℓ')).mpr (.inl ⟨id₀, v_r, hget, hf''⟩)⟩
    · rw [State.set_ne Ω v_r' hid] at hg₀
      exact .inl ((State.findSharedLoanVal?_eq_some_iff (hu ℓ')).mpr (.inl ⟨id₀, z₀, hg₀, hfz⟩))
  · exact .inl ((State.findSharedLoanVal?_eq_some_iff (hu ℓ')).mpr (.inr ⟨A₀, hA₀, z₀, hz₀, hfz⟩))

private theorem state_abs_rev_step_lift {Ω : State} {A : RegionAbs} {idx : Nat} {v_r v_r' u w : Val} {vh : ValHole}
    (hall : Ω.AllUniqueAbs) (hu : Ω.UniqueLoanShr)
    (hu' : (Ω.updateAbsVals A.absId (A.vals.set idx v_r')).UniqueLoanShr)
    (hA : Ω.findAbs? A.absId = some A) (hidx : A.vals[idx]? = some v_r)
    (hvl : v_r.lookup vh = some u) (hvu : v_r.update vh w = some v_r')
    (hcu : ∀ ℓ', u.containsLoanShr ℓ' = Bool.false) (hcw : ∀ ℓ', w.containsLoanShr ℓ' = Bool.false) :
    ∀ ℓ' w_s', (Ω.updateAbsVals A.absId (A.vals.set idx v_r')).findSharedLoanVal? ℓ' = some w_s' →
      Ω.findSharedLoanVal? ℓ' = some w_s' ∨
        ∃ vh' w_s, w_s'.lookup vh' = some w ∧ w_s'.update vh' u = some w_s ∧
          Ω.findSharedLoanVal? ℓ' = some w_s := by
  have hmemA := List.mem_of_find?_eq_some hA
  have hvl' : v_r'.lookup vh = some w := Val.lookup_of_update hvu
  have hvu' : v_r'.update vh u = some v_r := by rw [Val.update_idem hvu, Val.update_self_of_lookup hvl]
  intro ℓ' w_s' hfw'
  rcases (State.findSharedLoanVal?_eq_some_iff (hu' ℓ')).mp hfw' with ⟨id₀, z₀, hg₀, hfz⟩ | ⟨B', hB', z₀, hz₀, hfz⟩
  · exact .inl ((State.findSharedLoanVal?_eq_some_iff (hu ℓ')).mpr (.inl ⟨id₀, z₀, hg₀, hfz⟩))
  · rcases List.mem_map.mp hB' with ⟨A₀, hA₀, rfl⟩
    by_cases hBid : A₀.absId = A.absId
    · have hBA : A₀ = A := abs_eq_of_nodup_absId hall hA₀ hmemA hBid
      subst A₀; simp only [beq_self_eq_true, ↓reduceIte] at hz₀
      obtain ⟨j, hj_lt, rfl⟩ := List.mem_iff_getElem.mp hz₀
      have hj_lt₀ : j < A.vals.length := by simpa using hj_lt
      by_cases hji : j = idx
      · subst hji; simp only [List.getElem_set_self] at hfz
        rcases val_findSharedLoan?_of_update_no_loanShr_lift hvl' hvu' (hcw ℓ') (hcu ℓ') hfz with
          heq | ⟨vh', w_s, hl'', hu'', hf''⟩
        · exact .inl ((State.findSharedLoanVal?_eq_some_iff (hu ℓ')).mpr (.inr ⟨A, hmemA, v_r, List.mem_of_getElem? hidx, heq⟩))
        · exact .inr ⟨vh', w_s, hl'', hu'', (State.findSharedLoanVal?_eq_some_iff (hu ℓ')).mpr
            (.inr ⟨A, hmemA, v_r, List.mem_of_getElem? hidx, hf''⟩)⟩
      · simp only [List.getElem_set_ne (Ne.symm hji)] at hfz
        exact .inl ((State.findSharedLoanVal?_eq_some_iff (hu ℓ')).mpr (.inr ⟨A, hmemA, A.vals[j], List.getElem_mem hj_lt₀, hfz⟩))
    · simp only [beq_false_of_ne hBid, Bool.false_eq_true, ↓reduceIte] at hz₀
      exact .inl ((State.findSharedLoanVal?_eq_some_iff (hu ℓ')).mpr (.inr ⟨A₀, hA₀, z₀, hz₀, hfz⟩))

private theorem valMatchesLLBCShr_of_update_same_lift {L : Loan → LLBC.Loan} {S : ShrCtx} {ρ : DataEnv}
    {S_sym : SymCtx} {v v' u w : Val} {vh : ValHole} {v_llbc : LLBC.Val} {hv : DataVal}
    (huw : ∀ {u_llbc hu}, ValMatchesLLBCShr L S ρ u u_llbc hu S_sym → ValMatchesLLBCShr L S ρ w u_llbc hu S_sym)
    (hvl : v.lookup vh = some u) (hvu : v.update vh w = some v')
    (hm : ValMatchesLLBCShr L S ρ v v_llbc hv S_sym) :
    ValMatchesLLBCShr L S ρ v' v_llbc hv S_sym := by
  induction v generalizing vh v' v_llbc hv with
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | symB _ _ | ignored _ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, _, rfl⟩
    · cases hvl; cases hvu; exact huw hm
    · rw [Val.lookup_prepend] at hvl; cases δ₀ <;> cases hvl
  | left z τ₁ ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · cases hvl; cases hvu; exact huw hm
    · rw [Val.lookup_prepend] at hvl; rw [Val.update_prepend] at hvu
      cases δ₀ <;> simp only [Val.lookup, Option.map_eq_some_iff] at hvl hvu <;> try contradiction
      rcases hvu with ⟨z', hup, rfl⟩; rcases hm with ⟨u₀, τ₁', hv₀, rfl, hsz, rfl, hm₀⟩
      exact ⟨u₀, τ₁', hv₀, rfl, hsz, rfl, ih hvl hup hm₀⟩
  | right z τ₀ ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · cases hvl; cases hvu; exact huw hm
    · rw [Val.lookup_prepend] at hvl; rw [Val.update_prepend] at hvu
      cases δ₀ <;> simp only [Val.lookup, Option.map_eq_some_iff] at hvl hvu <;> try contradiction
      rcases hvu with ⟨z', hup, rfl⟩; rcases hm with ⟨u₀, τ₀', hv₀, rfl, hsz, rfl, hm₀⟩
      exact ⟨u₀, τ₀', hv₀, rfl, hsz, rfl, ih hvl hup hm₀⟩
  | borrowMut ℓ₀ z ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · cases hvl; cases hvu; exact huw hm
    · rw [Val.lookup_prepend] at hvl; rw [Val.update_prepend] at hvu
      cases δ₀ <;> simp only [Val.lookup, Option.map_eq_some_iff] at hvl hvu <;> try contradiction
      rcases hvu with ⟨z', hup, rfl⟩; rcases hm with ⟨u₀, rfl, hm₀⟩
      exact ⟨u₀, rfl, ih hvl hup hm₀⟩
  | loanShr ℓ₀ z ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · cases hvl; cases hvu; exact huw hm
    · rw [Val.lookup_prepend] at hvl; rw [Val.update_prepend] at hvu
      cases δ₀ <;> simp only [Val.lookup, Option.map_eq_some_iff] at hvl hvu <;> try contradiction
      rcases hvu with ⟨z', hup, rfl⟩; rcases hm with ⟨hS, hm₀⟩
      exact ⟨hS, ih hvl hup hm₀⟩
  | pair z₀ z₁ ih₀ ih₁ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · cases hvl; cases hvu; exact huw hm
    · rw [Val.lookup_prepend] at hvl; rw [Val.update_prepend] at hvu
      rcases hm with ⟨u₀, u₁, hv₀, hv₁, rfl, rfl, hm₀, hm₁⟩
      cases δ₀ <;> simp only [Val.lookup, Option.map_eq_some_iff] at hvl hvu <;> try contradiction
      · rcases hvu with ⟨z₀', hup, rfl⟩; exact ⟨u₀, u₁, hv₀, hv₁, rfl, rfl, ih₀ hvl hup hm₀, hm₁⟩
      · rcases hvu with ⟨z₁', hup, rfl⟩; exact ⟨u₀, u₁, hv₀, hv₁, rfl, rfl, hm₀, ih₁ hvl hup hm₁⟩

private theorem evalVal_imp_of_step_not_bot_lift {Ω_l Ω_r : State} {ρ : DataEnv} {τ₁ τ₂ : Ty}
    (hstep : ∀ ℓ' w_s, Ω_l.findSharedLoanVal? ℓ' = some w_s →
      Ω_r.findSharedLoanVal? ℓ' = some w_s ∨
        ∃ vh' w_s', w_s.lookup vh' = some (.bot τ₁) ∧ w_s.update vh' (.bot τ₂) = some w_s' ∧
          Ω_r.findSharedLoanVal? ℓ' = some w_s')
    {z : Val} {hv_z : DataVal} (hev : EvalValData Ω_l ρ z (some hv_z)) :
    EvalValData Ω_r ρ z (some hv_z) := by
  suffices h : ∀ hv?, EvalValData Ω_l ρ z hv? → ∀ {hv_z}, hv? = some hv_z → EvalValData Ω_r ρ z hv? from
    h (some hv_z) hev rfl
  clear hev hv_z
  intro hv? hev
  induction hev with
  | lit l => intro _ _; exact .lit l
  | rawPtr bi off τ => intro _ _; exact .rawPtr bi off τ
  | sym σ τ => intro _ _; exact .sym σ τ
  | symB σ τ => intro _ _; exact .symB σ τ
  | bot | loanMut | ignored => intro _ h; cases h
  | @pair _ _ hv₀? hv₁? _ _ ih₀ ih₁ =>
    intro _ hp; cases hv₀? <;> cases hv₁? <;> simp [pairDataOpt] at hp
    exact .pair (ih₀ rfl) (ih₁ rfl)
  | @left _ _ hv₀? _ ih => intro _ hl; cases hv₀? <;> simp at hl; exact .left _ (ih rfl)
  | @right _ _ hv₀? _ ih => intro _ hr; cases hv₀? <;> simp at hr; exact .right _ (ih rfl)
  | borrowMut _ _ ih => intro _ h; exact .borrowMut _ (ih h)
  | loanShr _ _ ih => intro _ h; exact .loanShr _ (ih h)
  | @borrowShr ℓ' τ' w' hv'? hfw hew ih =>
    intro _ hs
    rcases hstep ℓ' w' hfw with hfw' | ⟨vh', _, hl', _, _⟩
    · exact .borrowShr τ' hfw' (ih hs)
    · exact False.elim (evalVal_not_lookup_bot_lift hl' (hs ▸ hew))
  | @borrowRes ℓ' τ' w' hv'? hfw hew ih =>
    intro _ hs
    rcases hstep ℓ' w' hfw with hfw' | ⟨vh', _, hl', _, _⟩
    · exact .borrowRes τ' hfw' (ih hs)
    · exact False.elim (evalVal_not_lookup_bot_lift hl' (hs ▸ hew))

private theorem agree_of_step_not_bot_lift {qTargets : FracMap} {Ω_l Ω_r : State}
    {ρ : DataEnv} {S : ShrCtx} {τ₁ τ₂ : Ty}
    (hstep : ∀ ℓ' w_s, Ω_l.findSharedLoanVal? ℓ' = some w_s →
      Ω_r.findSharedLoanVal? ℓ' = some w_s ∨
        ∃ vh' w_s', w_s.lookup vh' = some (.bot τ₁) ∧ w_s.update vh' (.bot τ₂) = some w_s' ∧
          Ω_r.findSharedLoanVal? ℓ' = some w_s')
    (hagree : ShrCtxLocalEvalAgree qTargets Ω_l ρ S) : ShrCtxLocalEvalAgree qTargets Ω_r ρ S := by
  intro ℓ u_pl hv_s hq hS
  obtain ⟨w_s, hfw, hew⟩ := hagree ℓ u_pl hv_s hq hS
  rcases hstep ℓ w_s hfw with hfw' | ⟨vh', _, hl', _, _⟩
  · exact ⟨w_s, hfw', evalVal_imp_of_step_not_bot_lift hstep hew⟩
  · exact False.elim (evalVal_not_lookup_bot_lift hl' hew)

section NestedHoleAndEnvLifting

variable {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
  {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]

theorem stateRel_botCongr_nested_sound
    {γt : LLBC.ThreadId} {M : CoPset}
    {bMap : Var → Option PL.BlockId} {qTargets : FracMap}
    {L_ext : Loan → Option LLBC.Loan} {S_ext : ShrCtx} {ctx : NestedResCtx GF}
    {Ω_l : State} {ρ : SemEnv Eff} {h : Hole} {τ₁ τ₂ : Ty} {Ω_r : State}
    (hwf : NestedReorgBaseWF Ω_l ρ) (hlook : Ω_l.lookup h = some (.bot τ₁))
    (hupd : Ω_l.update h (.bot τ₂) = some Ω_r)
    (heq : EqUpToRegions τ₁ τ₂) (huniq : h.UniqueAbsIn Ω_l)
    (hnotInBor : h.insideAbs = Bool.true → valHoleHasBorrowMut (holeToValHole h) = Bool.false)
    {S_sym_ext : SymCtx} :
    OwnStateNestedBaseFrameAt (GF := GF) γt M bMap qTargets L_ext S_ext ctx Ω_l ρ S_sym_ext ⊢
      |={M}=> ⌜NestedReorgBaseWF Ω_r ρ⌝ ∗
        OwnStateNestedBaseFrameAt γt M bMap qTargets L_ext S_ext ctx Ω_r ρ S_sym_ext := by
  have hwf' := hwf.preserves_botCongr hlook hupd heq huniq hnotInBor
  have hstep_bot : ∀ ℓ' w_s, Ω_l.findSharedLoanVal? ℓ' = some w_s →
      Ω_r.findSharedLoanVal? ℓ' = some w_s ∨
        ∃ vh' w_s', w_s.lookup vh' = some (.bot τ₁) ∧ w_s.update vh' (.bot τ₂) = some w_s' ∧
          Ω_r.findSharedLoanVal? ℓ' = some w_s' := by
    cases hins : h.insideAbs
    · exact state_findSharedLoanVal?_of_update_no_loanShr_lift hwf.uniqueLoanShr hwf'.uniqueLoanShr
        hins hlook hupd (fun _ => rfl) (fun _ => rfl)
    · obtain ⟨aid, idx, A, v_r, v_r', _, hfind, hidx, _, hvl, hvu, rfl⟩ :=
        abs_lookup_update_of_insideAbs_true hins hlook hupd
      have haid : aid = A.absId := (beq_iff_eq.mp (List.find?_some (p := fun B : RegionAbs => B.absId == aid) hfind)).symm
      subst haid
      exact state_abs_findSharedLoanVal?_of_update_no_loanShr_lift hwf.wf.allUniqueAbs
        hwf.uniqueLoanShr hwf'.uniqueLoanShr hfind hidx hvl hvu (fun _ => rfl) (fun _ => rfl)
  have hrev_bot : ∀ ℓ' w_s', Ω_r.findSharedLoanVal? ℓ' = some w_s' →
      Ω_l.findSharedLoanVal? ℓ' = some w_s' ∨
        ∃ vh' w_s, w_s'.lookup vh' = some (.bot τ₂) ∧ w_s'.update vh' (.bot τ₁) = some w_s ∧
          Ω_l.findSharedLoanVal? ℓ' = some w_s := by
    cases hins : h.insideAbs
    · exact state_nonAbs_rev_step_lift hwf.uniqueLoanShr hwf'.uniqueLoanShr
        hins hlook hupd (fun _ => rfl) (fun _ => rfl)
    · obtain ⟨aid, idx, A, v_r, v_r', _, hfind, hidx, _, hvl, hvu, rfl⟩ :=
        abs_lookup_update_of_insideAbs_true hins hlook hupd
      have haid : aid = A.absId := (beq_iff_eq.mp (List.find?_some (p := fun B : RegionAbs => B.absId == aid) hfind)).symm
      subst haid
      exact state_abs_rev_step_lift hwf.wf.allUniqueAbs hwf.uniqueLoanShr hwf'.uniqueLoanShr
        hfind hidx hvl hvu (fun _ => rfl) (fun _ => rfl)
  have hcompat : FindSharedLoanCompatLift2 ρ.vars Ω_l Ω_r :=
    FindSharedLoanCompatLift2.of_bi_steps (fun _ => rfl) (fun _ => rfl)
      (fun hvl' hvu' hm => valMatchesLLBCShr_of_update_same_lift (fun {u_llbc hu} hm' => by
        rcases hm' with ⟨τ', rfl, hsz⟩
        exact ⟨τ', rfl, hsz.trans (sizeof_eq_of_eqUpToRegions heq)⟩) hvl' hvu' hm)
      hstep_bot hrev_bot
  refine stateRel_nonAbs_val_congr_nested_sound hwf hlook hupd hwf' hnotInBor rfl rfl rfl rfl
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) .nil (fun _ _ _ => rfl)
    hcompat (agree_of_step_not_bot_lift hstep_bot)
    (fun {L S S_sym fb fl u_llbc hu} => by
      dsimp only [OwnValLoanFrac]
      iintro ⟨%τ', %hvl, %hsz, %hfb, %hfl⟩
      iexists τ'; ipureintro
      exact ⟨hvl, hsz.trans (sizeof_eq_of_eqUpToRegions heq), hfb, hfl⟩)
    (fun {L S S_sym q a fb fl u_llbc hu} => by
      dsimp only [OwnShrPayload]
      iintro ⟨%τ', %hp, Hcells⟩
      rcases hp with ⟨hvl, hsz, hfb, hfl⟩
      iexists τ'; isplitl []
      · ipureintro; exact ⟨hvl, hsz.trans (sizeof_eq_of_eqUpToRegions heq), hfb, hfl⟩
      · iexact Hcells)
    (fun _ hidx hvl hvu =>
      NestedShrTriple.set_of_le hidx (ShrSkelLe.of_update hvl hvu (ShrSkelLe.of_noLoanShr rfl)))

theorem stateRel_borrowCongr_nested_sound
    {γt : LLBC.ThreadId} {M : CoPset}
    {bMap : Var → Option PL.BlockId} {qTargets : FracMap}
    {L_ext : Loan → Option LLBC.Loan} {S_ext : ShrCtx} {ctx : NestedResCtx GF}
    {Ω_l : State} {ρ : SemEnv Eff} {h : Hole} {ℓ : Loan} {τ₁ τ₂ : Ty} {u w : Val} {Ω_r : State}
    (hwf : NestedReorgBaseWF Ω_l ρ)
    (huw : (u = .borrowShr ℓ τ₁ ∧ w = .borrowShr ℓ τ₂) ∨ (u = .borrowRes ℓ τ₁ ∧ w = .borrowRes ℓ τ₂))
    (hlook : Ω_l.lookup h = some u) (hupd : Ω_l.update h w = some Ω_r)
    (heq : EqUpToRegions τ₁ τ₂) (huniq : h.UniqueAbsIn Ω_l)
    (hnotInBor : h.insideAbs = Bool.true → valHoleHasBorrowMut (holeToValHole h) = Bool.false)
    {S_sym_ext : SymCtx} :
    OwnStateNestedBaseFrameAt (GF := GF) γt M bMap qTargets L_ext S_ext ctx Ω_l ρ S_sym_ext ⊢
      |={M}=> ⌜NestedReorgBaseWF Ω_r ρ⌝ ∗
        OwnStateNestedBaseFrameAt γt M bMap qTargets L_ext S_ext ctx Ω_r ρ S_sym_ext := by
  have hwf' := hwf.preserves_borrowCongr huw hlook hupd heq huniq hnotInBor
  have hcu : ∀ ℓ', u.containsLoanShr ℓ' = Bool.false := fun ℓ' => by
    rcases huw with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> rfl
  have hcw : ∀ ℓ', w.containsLoanShr ℓ' = Bool.false := fun ℓ' => by
    rcases huw with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rfl
  have hstep_bor : ∀ ℓ' w_s, Ω_l.findSharedLoanVal? ℓ' = some w_s →
      Ω_r.findSharedLoanVal? ℓ' = some w_s ∨
        ∃ vh' w_s', w_s.lookup vh' = some u ∧ w_s.update vh' w = some w_s' ∧
          Ω_r.findSharedLoanVal? ℓ' = some w_s' := by
    cases hins : h.insideAbs
    · exact state_findSharedLoanVal?_of_update_no_loanShr_lift hwf.uniqueLoanShr hwf'.uniqueLoanShr
        hins hlook hupd hcu hcw
    · obtain ⟨aid, idx, A, v_r, v_r', _, hfind, hidx, _, hvl, hvu, rfl⟩ :=
        abs_lookup_update_of_insideAbs_true hins hlook hupd
      have haid : aid = A.absId := (beq_iff_eq.mp (List.find?_some (p := fun B : RegionAbs => B.absId == aid) hfind)).symm
      subst haid
      exact state_abs_findSharedLoanVal?_of_update_no_loanShr_lift hwf.wf.allUniqueAbs
        hwf.uniqueLoanShr hwf'.uniqueLoanShr hfind hidx hvl hvu hcu hcw
  have hrev_bor : ∀ ℓ' w_s', Ω_r.findSharedLoanVal? ℓ' = some w_s' →
      Ω_l.findSharedLoanVal? ℓ' = some w_s' ∨
        ∃ vh' w_s, w_s'.lookup vh' = some w ∧ w_s'.update vh' u = some w_s ∧
          Ω_l.findSharedLoanVal? ℓ' = some w_s := by
    cases hins : h.insideAbs
    · exact state_nonAbs_rev_step_lift hwf.uniqueLoanShr hwf'.uniqueLoanShr hins hlook hupd hcu hcw
    · obtain ⟨aid, idx, A, v_r, v_r', _, hfind, hidx, _, hvl, hvu, rfl⟩ :=
        abs_lookup_update_of_insideAbs_true hins hlook hupd
      have haid : aid = A.absId := (beq_iff_eq.mp (List.find?_some (p := fun B : RegionAbs => B.absId == aid) hfind)).symm
      subst haid
      exact state_abs_rev_step_lift hwf.wf.allUniqueAbs hwf.uniqueLoanShr hwf'.uniqueLoanShr
        hfind hidx hvl hvu hcu hcw
  have hcompat : FindSharedLoanCompatLift2 ρ.vars Ω_l Ω_r :=
    FindSharedLoanCompatLift2.of_bi_steps hcu hcw
      (fun hvl' hvu' hm => valMatchesLLBCShr_of_update_same_lift (fun {u_llbc hu} hm' => by
        rcases huw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact hm') hvl' hvu' hm)
      hstep_bor hrev_bor
  have hno_eq : valHasNoBorrowMutAndLoans w = valHasNoBorrowMutAndLoans u := by
    rcases huw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
  have hbot_eq : w.isBot = u.isBot := by rcases huw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
  have hbm_eq : activeBorrowMutTys w = activeBorrowMutTys u := by rcases huw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
  have hlm_eq : activeLoanMutTys w = activeLoanMutTys u := by rcases huw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
  have hbr_eq : ∀ ℓ', w.containsBorrowShrRes ℓ' = u.containsBorrowShrRes ℓ' := fun ℓ' => by
    rcases huw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
  have hlm_b : ∀ ℓ', w.containsLoanMut ℓ' = u.containsLoanMut ℓ' := fun ℓ' => by
    rcases huw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
  have hl_b : ∀ ℓ', w.containsLoan ℓ' = u.containsLoan ℓ' := fun ℓ' => by
    rcases huw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
  have hsb_p : (valAllSymBs w).Perm (valAllSymBs u) := by rcases huw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact .nil
  refine stateRel_nonAbs_val_congr_nested_sound hwf hlook hupd hwf' hnotInBor hno_eq hbot_eq hbm_eq hlm_eq
    hbr_eq (fun ℓ' => by rcases huw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl)
    (fun ℓ' => (hcw ℓ').trans (hcu ℓ').symm) hlm_b hl_b hsb_p
    (fun _ _ _ => by rcases huw with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rfl)
    hcompat (agree_of_step_update_borrow_lift huw hstep_bor)
    (fun {L S S_sym fb fl u_llbc hu} => by
      rcases huw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact .rfl)
    (fun {L S S_sym q a fb fl u_llbc hu} => by
      rcases huw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact .rfl)
    (fun _ hidx hvl hvu =>
      NestedShrTriple.set_of_le hidx (ShrSkelLe.of_update hvl hvu
        (ShrSkelLe.of_noLoanShr (by rcases huw with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rfl))))

private theorem defaultVal_of_isAnonClearable_lift {γt : LLBC.ThreadId} {Ω : State} {ρ : DataEnv} {v : Val}
    (hclear : v.isAnonClearable = Bool.true) :
    ∃ v_llbc : LLBC.Val, ∃ hv : DataVal,
      EvalValDefaultData Ω ρ v (some hv) ∧
      valHasNoBorrowMutAndLoans v = Bool.true ∧
      (∀ ℓ, v.containsLoanShr ℓ = Bool.false) ∧
      (∀ ℓ, v.containsLoanMut ℓ = Bool.false) ∧
      (∀ ℓ, v.containsBorrowShrRes ℓ = Bool.false) ∧
      (∀ ℓ, v.findSharedLoan? ℓ = none) ∧
      valAllSymBs v = [] ∧
      ∀ {L S S_sym}, ⊢ OwnValLoanFrac (GF := GF) γt L S ρ FracMap.empty FracMap.empty v v_llbc hv S_sym := by
  induction v with
  | lit l =>
    refine ⟨.lit (toLLBCLit l), .lit (evalLitData l), .lit l, rfl, fun _ => rfl, fun _ => rfl,
      fun _ => rfl, fun _ => rfl, rfl, fun {L S _} => ?_⟩
    dsimp only [OwnValLoanFrac]; ipureintro; exact ⟨rfl, rfl, rfl, rfl⟩
  | rawPtr bi off τ =>
    refine ⟨.rawPtr bi off, .rawPtr bi off, .rawPtr bi off τ, rfl, fun _ => rfl, fun _ => rfl,
      fun _ => rfl, fun _ => rfl, rfl, fun {L S _} => ?_⟩
    dsimp only [OwnValLoanFrac]; ipureintro; exact ⟨rfl, rfl, rfl, rfl⟩
  | bot τ =>
    refine ⟨.bot (toLLBCTy τ), defaultDataVal τ, .bot τ, rfl, fun _ => rfl, fun _ => rfl,
      fun _ => rfl, fun _ => rfl, rfl, fun {L S _} => ?_⟩
    dsimp only [OwnValLoanFrac]; iexists (toLLBCTy τ); ipureintro; exact ⟨rfl, sizeof_toLLBCTy τ, rfl, rfl⟩
  | pair v₀ v₁ ih₀ ih₁ =>
    simp only [Val.isAnonClearable, Bool.and_eq_true] at hclear
    obtain ⟨vl₀, hv₀, hev₀, hb₀, hls₀, hlm₀, hbr₀, hfs₀, hsb₀, Hov₀⟩ := ih₀ hclear.1
    obtain ⟨vl₁, hv₁, hev₁, hb₁, hls₁, hlm₁, hbr₁, hfs₁, hsb₁, Hov₁⟩ := ih₁ hclear.2
    refine ⟨.pair vl₀ vl₁, .pair hv₀ hv₁, by simpa [pairDataOpt] using EvalValDefaultData.pair hev₀ hev₁,
      by simp [valHasNoBorrowMutAndLoans, hb₀, hb₁],
      fun ℓ => by simp [Val.containsLoanShr, hls₀, hls₁],
      fun ℓ => by simp [Val.containsLoanMut, hlm₀, hlm₁],
      fun ℓ => by simp [Val.containsBorrowShrRes, hbr₀, hbr₁],
      fun ℓ => by simp [Val.findSharedLoan?, hfs₀, hfs₁],
      by simp [valAllSymBs, hsb₀, hsb₁],
      fun {L S S_sym} => ?_⟩
    dsimp only [OwnValLoanFrac]
    iexists vl₀, vl₁, hv₀, hv₁, FracMap.empty, FracMap.empty, FracMap.empty, FracMap.empty
    isplitl []
    · ipureintro; exact ⟨rfl, rfl, (FracMap.empty_add FracMap.empty).symm, (FracMap.empty_add FracMap.empty).symm⟩
    · isplitl []; · iapply (Hov₀ (L := L) (S := S) (S_sym := S_sym))
      · iapply (Hov₁ (L := L) (S := S) (S_sym := S_sym))
  | left v' τ₁ ih =>
    obtain ⟨vl, hv, hev, hb, hls, hlm, hbr, hfs, hsb, Hov⟩ := ih hclear
    refine ⟨.left vl (toLLBCTy τ₁), .inl hv, by simpa using EvalValDefaultData.left τ₁ hev,
      hb, hls, hlm, hbr, hfs, hsb, fun {L S S_sym} => ?_⟩
    dsimp only [OwnValLoanFrac]; iexists vl, (toLLBCTy τ₁), hv
    isplitl []; · ipureintro; exact ⟨rfl, sizeof_toLLBCTy τ₁, rfl⟩
    · iapply (Hov (L := L) (S := S) (S_sym := S_sym))
  | right v' τ₀ ih =>
    obtain ⟨vl, hv, hev, hb, hls, hlm, hbr, hfs, hsb, Hov⟩ := ih hclear
    refine ⟨.right vl (toLLBCTy τ₀), .inr hv, by simpa using EvalValDefaultData.right τ₀ hev,
      hb, hls, hlm, hbr, hfs, hsb, fun {L S S_sym} => ?_⟩
    dsimp only [OwnValLoanFrac]; iexists vl, (toLLBCTy τ₀), hv
    isplitl []; · ipureintro; exact ⟨rfl, sizeof_toLLBCTy τ₀, rfl⟩
    · iapply (Hov (L := L) (S := S) (S_sym := S_sym))
  | sym _ _ | symB _ _ | loanMut _ _ | borrowMut _ _ | loanShr _ _ | borrowShr _ _ | borrowRes _ _ | ignored _ =>
    simp [Val.isAnonClearable] at hclear

private theorem foldEnvFrac_set_of_none_lift {Ω : State} (fracs : Ident → FracMap) (f_w : FracMap)
    {id : Ident} {w : Val} (hnone : Ω id = none) :
    foldEnvFrac (Ω.set id w).env (fun id' => if id' == id then f_w else fracs id') =
      FracMap.add f_w (foldEnvFrac Ω.env fracs) := by
  dsimp only [State.set]
  rw [foldEnvFrac_insert _ hnone]
  simp only [beq_self_eq_true, ↓reduceIte]
  congr 1
  exact foldEnvFrac_congr fun id' _ hg' => by
    have hne : id' ≠ id := fun h => by
      subst h; dsimp only [State.get?] at hnone; rw [hnone] at hg'; cases hg'
    simp [hne]

private theorem translateValITree_isAnonClearable_eq_ret_lift {Ω : State} {ρ : SemEnv Eff}
    {v : Val} {f : SemEnv Eff → LeanDev.ITree.ITree (LeanDev.ITree.BaseE ⊕ₑ Eff) DataVal}
    {hv? : Option DataVal} {hv : DataVal} (hclear : v.isAnonClearable = Bool.true)
    (htr : TranslateValITree Ω v f) (hev : EvalValDefaultData Ω ρ.vars v hv?) (heq : hv? = some hv) :
    f ρ = LeanDev.ITree.ITree.ret hv := by
  induction htr generalizing hv? hv with
  | lit _ | rawPtr _ _ _ | bot _ => cases hev; cases heq; rfl
  | pair _ _ ih₀ ih₁ =>
    simp only [Val.isAnonClearable, Bool.and_eq_true] at hclear
    cases hev with
    | pair he₀ he₁ =>
      rename_i dv₀? dv₁?
      cases dv₀? <;> cases dv₁? <;> simp [pairDataOpt] at heq
      subst heq
      simp [ih₀ hclear.1 he₀ rfl, ih₁ hclear.2 he₁ rfl, LeanDev.ITree.bind_ret]
  | left _ _ ih =>
    cases hev with
    | left _ he' =>
      rename_i dv?
      cases dv? <;> simp at heq
      subst heq
      simp [ih hclear he' rfl, LeanDev.ITree.bind_ret]
  | right _ _ ih =>
    cases hev with
    | right _ he' =>
      rename_i dv?
      cases dv? <;> simp at heq
      subst heq
      simp [ih hclear he' rfl, LeanDev.ITree.bind_ret]
  | sym _ _ | symB _ _ | borrowMut _ _ | loanShr _ _ | borrowShr _ _ | borrowRes _ _ | loanMut _ _ | ignored _ =>
    simp [Val.isAnonClearable] at hclear

private theorem val_containsSym_false_of_isAnonClearable_lift {v : Val}
    (hclear : v.isAnonClearable = Bool.true) (σ : SymId) : v.containsSym σ = Bool.false := by
  induction v with
  | lit _ | rawPtr _ _ _ | bot _ => rfl
  | pair _ _ ih₀ ih₁ =>
    simp only [Val.isAnonClearable, Bool.and_eq_true] at hclear
    simp [Val.containsSym, ih₀ hclear.1, ih₁ hclear.2]
  | left _ _ ih | right _ _ ih => exact ih hclear
  | sym _ _ | symB _ _ | borrowMut _ _ | loanShr _ _ | borrowShr _ _ | borrowRes _ _ | loanMut _ _ | ignored _ =>
    simp [Val.isAnonClearable] at hclear

theorem stateRel_anonValue_nested_sound
    {γt : LLBC.ThreadId} {M : CoPset} {R : Type}
    {bMap : Var → Option PL.BlockId} {qTargets : FracMap}
    {L_ext : Loan → Option LLBC.Loan} {S_ext : ShrCtx} {ctx : NestedResCtx GF}
    {Ω_l : State} {ρ : SemEnv Eff} {u : Unnamed} {v : Val}
    {f_v : SemEnv Eff → LeanDev.ITree.ITree (LeanDev.ITree.BaseE ⊕ₑ Eff) DataVal}
    {k_r : ContITree Eff R} {Φ_fail : LeanDev.ITree.Iris.FailPost GF} {Φ : R → Iris.IProp GF}
    (hwf : NestedReorgBaseWF Ω_l ρ) (hfresh : Ω_l (.unnamed u) = none)
    (hclear : v.isAnonClearable = Bool.true) (htr : TranslateValITree Ω_l v f_v)
    {S_sym_ext : SymCtx} :
    OwnStateNestedBaseFrameAt (GF := GF) γt M bMap qTargets L_ext S_ext ctx Ω_l ρ S_sym_ext -∗
      LeanDev.ITree.Iris.wpMWithFail M Φ_fail
        (LeanDev.ITree.ITree.bind (f_v ρ) fun hv => k_r (ρ.setVar (.anon u) hv)) Φ ={M}=∗
      ∃ ρ', ⌜NestedReorgBaseWF (Ω_l.set (.unnamed u) v) ρ'⌝ ∗
        OwnStateNestedBaseFrameAt γt M bMap qTargets L_ext S_ext ctx (Ω_l.set (.unnamed u) v) ρ' S_sym_ext ∗
        LeanDev.ITree.Iris.wpMWithFail M Φ_fail (k_r ρ') Φ := by
  obtain ⟨v_llbc, hv, hev_def, hnobm, hls, hlm, hbr, hfs, hsb, Hov⟩ :=
    defaultVal_of_isAnonClearable_lift (γt := γt) (GF := GF) (Ω := Ω_l) (ρ := ρ.vars) hclear
  let ρ' := ρ.setVar (.anon u) hv
  have hρ_sym : ∀ σ, ρ'.vars.lookup? (.sym σ) = ρ.vars.lookup? (.sym σ) := fun σ => by
    simp [ρ', SemEnv.setVar, DataEnv.lookup?_set]
  have hwf' := hwf.preserves_anonValue hfresh hclear htr hρ_sym
  have hfv_ret : f_v ρ = LeanDev.ITree.ITree.ret hv :=
    translateValITree_isAnonClearable_eq_ret_lift hclear htr hev_def rfl
  have hcs_st : ∀ ℓ', (Ω_l.set (.unnamed u) v).containsLoanShr ℓ' → Ω_l.containsLoanShr ℓ' := by
    rintro ℓ' (⟨id', w', hg', hc'⟩ | hA)
    · by_cases hid' : id' = .unnamed u
      · subst hid'; rw [State.set_self] at hg'; cases hg'; rw [hls ℓ'] at hc'; cases hc'
      · rw [State.set_ne _ _ hid'] at hg'; exact .inl ⟨id', w', hg', hc'⟩
    · exact .inr hA
  have hfind_st : ∀ ℓ', (Ω_l.set (.unnamed u) v).findSharedLoanVal? ℓ' = Ω_l.findSharedLoanVal? ℓ' := by
    intro ℓ'; apply Option.ext; intro w_s
    rw [State.findSharedLoanVal?_eq_some_iff (hwf'.uniqueLoanShr ℓ'),
      State.findSharedLoanVal?_eq_some_iff (hwf.uniqueLoanShr ℓ')]
    constructor <;> rintro (⟨id', z', hg', hfz⟩ | hA)
    · by_cases hid' : id' = .unnamed u
      · subst hid'; rw [State.set_self] at hg'; cases hg'; rw [hfs ℓ'] at hfz; cases hfz
      · rw [State.set_ne _ _ hid'] at hg'; exact .inl ⟨id', z', hg', hfz⟩
    · exact .inr hA
    · have hne : id' ≠ .unnamed u := fun he => by subst he; rw [hfresh] at hg'; cases hg'
      exact .inl ⟨id', z', by rw [State.set_ne _ _ hne]; exact hg', hfz⟩
    · exact .inr hA
  have hfold_eq : ∀ {fracsEnv : Ident → FracMap},
      foldEnvFrac (Ω_l.set (.unnamed u) v).env (fun id' => if id' == .unnamed u then FracMap.empty else fracsEnv id') =
        foldEnvFrac Ω_l.env fracsEnv := by
    intro fracsEnv
    rw [foldEnvFrac_set_of_none_lift fracsEnv FracMap.empty hfresh, FracMap.empty_add]
  iintro Hframe Hwp
  irevert Hwp
  dsimp only [LeanDev.ITree.Iris.wpMWithFail]
  rw [hfv_ret, LeanDev.ITree.bind_ret]
  iintro Hwp
  icases OwnStateNestedBaseFrameAt.destr $$ Hframe with
    ⟨%L, %S, %S_sym, %uMap, %fracsEnv, %loanFracsEnv, %fracsReq, %fracsOut,
      %f_pool, %ls_pool, %edges, %hExt, ⟨%hp, %hedges⟩, Henv, Habs, Hpool, Hsb⟩
  rcases hp with ⟨hnd, hsb_nd, hsb_some, hproj_some, hls_nd, hcov, hpool_res, hshr_e, hshr_a,
    hqt, hS, hval, hagree, hL_ext, hS_ext, hdag⟩
  have hmono_env : ∀ {id' w'}, Ω_l id' = some w' →
      OwnIdEntry (GF := GF) γt L S S_sym ρ.vars uMap bMap fracsEnv loanFracsEnv id' w' ⊢
      OwnIdEntry γt L S S_sym ρ'.vars uMap bMap fracsEnv loanFracsEnv id' w' := fun {id' w'} hget' =>
    OwnIdEntry.congr_env (GF := GF) (γt := γt) (L := L) (S := S) (S_sym := S_sym)
      (uMap := uMap) (bMap := bMap) (fracsEnv := fracsEnv) (loanFracsEnv := loanFracsEnv)
      (id := id') (v := w')
      (fun _ => by
        simp only [ρ', SemEnv.setVar, DataEnv.lookup?_set]
        split
        · rename_i heq; cases id' <;> simp [identKey] at heq; subst heq; rw [hfresh] at hget'; cases hget'
        · rfl)
      fun σ _ => (hρ_sym σ).symm
  ihave Hst : OwnStateNested γt M L S S_sym uMap bMap ctx fracsEnv loanFracsEnv fracsReq fracsOut
      f_pool qTargets ls_pool L_ext S_ext Ω_l ρ' $$ [Henv Habs Hpool Hsb]
  · dsimp only [OwnStateNested]; iexists edges; isplitl []
    · ipureintro
      exact ⟨⟨hnd, hsb_nd, hsb_some, hproj_some, hls_nd, hcov, hpool_res, hshr_e, hshr_a,
        hqt, hS,
        fun ℓ v_shr hf =>
          let ⟨u_pl, hv_s, hSℓ, hno, hm⟩ := hval ℓ v_shr hf
          ⟨u_pl, hv_s, hSℓ, hno, hm.congr_env fun σ _ => (hρ_sym σ).symm⟩,
        hagree.congr_env fun σ _ => (hρ_sym σ).symm, hL_ext, hS_ext, hdag⟩, hedges⟩
    isplitl [Henv]
    · iapply (BI.BigSepM.bigSepM_mono (M := StateF) hmono_env) $$ Henv
    isplitl [Habs]
    · iapply (OwnAbsListNested.congr_env (ρ := ρ) (ρ' := ρ') fun _ _ => rfl) $$ Habs
    · iframe Hpool Hsb
  let uMap' : Unnamed → Option LLBC.Unnamed := fun u' => if u' == u then none else uMap u'
  ihave Hw : OwnIdEntry (GF := GF) γt L S S_sym ρ'.vars uMap' bMap
      (fun id' => if id' == .unnamed u then FracMap.empty else fracsEnv id')
      (fun id' => if id' == .unnamed u then FracMap.empty else loanFracsEnv id') (.unnamed u) v $$ []
  · iapply (OwnIdEntry_equiv (.unnamed u) v).mpr
    iexists v_llbc, hv
    isplitl []
    · ipureintro; exact ⟨trivial, fun _ => hnobm, fun _ => by simp [ρ', SemEnv.setVar, DataEnv.lookup?_set]⟩
    · isplitl []; · simp only [uMap', idRtLoc?, beq_self_eq_true, ↓reduceIte, Option.map_none, optPointsToLoc]; iempintro
      · simp only [beq_self_eq_true, ↓reduceIte]
        iapply (OwnValLoanFrac.congr_env fun σ _ => (hρ_sym σ).symm)
        iapply (Hov (L := L) (S := S) (S_sym := S_sym))
  ihave Hout : (|={M}=> OwnStateNested γt M L S S_sym uMap' bMap ctx
      (fun id' => if id' == .unnamed u then FracMap.empty else fracsEnv id')
      (fun id' => if id' == .unnamed u then FracMap.empty else loanFracsEnv id')
      fracsReq fracsOut f_pool qTargets ls_pool L_ext S_ext (Ω_l.set (.unnamed u) v) ρ') $$ [Hst Hw]
  · iapply (OwnStateNested_insert_id_lift hfresh hsb
      (fun u' hne _ => by
        have hn : u' ≠ u := fun h => hne (congrArg Ident.unnamed h.symm)
        simp [uMap', hn])
      (fun _ _ _ => rfl) hls_nd hcov
      (fun ℓ' hc' => hpool_res ℓ' (hcs_st ℓ' hc'))
      (fun ℓ' ⟨id', z', hg', hcs⟩ => by
        simp only [hfold_eq]
        by_cases hid' : id' = .unnamed u
        · subst hid'; rw [State.set_self] at hg'; cases hg'; rw [hls ℓ'] at hcs; cases hcs
        · rw [State.set_ne _ _ hid'] at hg'; exact hshr_e ℓ' ⟨id', z', hg', hcs⟩)
      (fun ℓ' B hB hc' => by simp only [hfold_eq]; exact hshr_a ℓ' B hB hc')
      (fun ℓ' q hq => by
        obtain ⟨hbor, hnoc, hft⟩ := hqt ℓ' q hq
        simp only [hfold_eq]
        exact ⟨hbor.imp (fun ⟨id', z', hg', hc'⟩ => by
          have hne : id' ≠ .unnamed u := fun h => by subst h; rw [hfresh] at hg'; cases hg'
          exact ⟨id', z', by rw [State.set_ne _ _ hne]; exact hg', hc'⟩) id,
          fun hc' => hnoc (hcs_st ℓ' hc'), hft⟩)
      (fun ℓ' hs => by simp only [hfold_eq] at hs; exact hS ℓ' hs)
      (fun ℓ' v_s hfs => by
        rw [hfind_st ℓ'] at hfs
        obtain ⟨u_pl₀, hv_s₀, hS₀, hns₀, hm₀⟩ := hval ℓ' v_s hfs
        exact ⟨u_pl₀, hv_s₀, hS₀, hns₀, hm₀.congr_env fun σ _ => (hρ_sym σ).symm⟩)
      ((hagree.congr_env fun σ _ => (hρ_sym σ).symm).congr_state
        (fun ℓ' _ _ => hfind_st ℓ') (fun ℓ' _ => hfind_st ℓ'))
      (fun ℓ' _ _ => ⟨hls ℓ', hlm ℓ'⟩)) $$ Hst
    · iintro Hp; imodintro; iexact Hp
    · iexact Hw
  imod Hout with Hout
  imodintro; iexists ρ'
  isplitl []; · ipureintro; exact hwf'
  isplitr [Hwp]
  · dsimp only [OwnStateNestedBaseFrameAt]
    iexists L, S, S_sym, uMap', _, _, fracsReq, fracsOut, f_pool, ls_pool
    isplitl []
    · ipureintro; exact extSymCtxPin_set_lift hExt fun σ _ _ =>
        val_containsSym_false_of_isAnonClearable_lift hclear σ
    · iexact Hout
  · iexact Hwp

private theorem ownValLoanFrac_of_optShrTok_lift {γt : LLBC.ThreadId} {L : Loan → LLBC.Loan}
    {S : ShrCtx} {S_sym : SymCtx} {ρ : DataEnv} {ℓ₀ : Loan} (τ₀ : Ty) {q₀ : PosFrac} {hv : DataVal}
    (hS : ∃ u_pl, S ℓ₀ = some (u_pl, hv)) :
    optShrTok (GF := GF) γt L S ℓ₀ (some q₀.toShrFrac) ⊢
      OwnValLoanFrac γt L S ρ (FracMap.single ℓ₀ q₀.toShrFrac) FracMap.empty (.borrowShr ℓ₀ τ₀)
        (LLBC.Val.borrowShr (L ℓ₀)) hv S_sym := by
  obtain ⟨u_pl, hS_eq⟩ := hS
  unfold optShrTok OwnValLoanFrac
  iintro ⟨%a_pl, %u', %hv', %hS', Hshr, Haddr⟩
  have heq : u' = u_pl ∧ hv' = hv := by rw [hS_eq] at hS'; cases hS'; exact ⟨rfl, rfl⟩
  rcases heq with ⟨rfl, rfl⟩
  iexists q₀, a_pl, u', hv'
  isplitl []; · ipureintro; exact ⟨rfl, hS_eq, rfl, rfl, rfl⟩
  · iframe Hshr Haddr

theorem stateRel_freshSharedBorrow_nested_sound
    {γt : LLBC.ThreadId} {M : CoPset} {R : Type}
    {bMap : Var → Option PL.BlockId} {qTargets : FracMap}
    {L_ext : Loan → Option LLBC.Loan} {S_ext : ShrCtx} {ctx : NestedResCtx GF}
    {Ω_l : State} {ρ : SemEnv Eff} {u : Unnamed} {ℓ : Loan} {τ : Ty} {h : Hole} {v : Val}
    {f_v : SemEnv Eff → LeanDev.ITree.ITree (LeanDev.ITree.BaseE ⊕ₑ Eff) DataVal}
    {k_r : ContITree Eff R} {Φ_fail : LeanDev.ITree.Iris.FailPost GF} {Φ : R → Iris.IProp GF}
    (hwf : NestedReorgBaseWF Ω_l ρ) (hfresh : Ω_l (.unnamed u) = none)
    (hlook : Ω_l.lookup h = some (.loanShr ℓ v)) (he : HoleOrValITree Ω_l h v f_v)
    (hty : EqUpToRegions v.ty τ)
    {S_sym_ext : SymCtx} :
    OwnStateNestedBaseFrameAt (GF := GF) γt M bMap qTargets L_ext S_ext ctx Ω_l ρ S_sym_ext -∗
      LeanDev.ITree.Iris.wpMWithFail M Φ_fail
        (LeanDev.ITree.ITree.bind (f_v ρ) fun dv => k_r (ρ.setVar (.anon u) dv)) Φ ={M}=∗
      ∃ ρ', ⌜NestedReorgBaseWF (Ω_l.set (.unnamed u) (.borrowShr ℓ τ)) ρ'⌝ ∗
        OwnStateNestedBaseFrameAt γt M bMap qTargets L_ext S_ext ctx
          (Ω_l.set (.unnamed u) (.borrowShr ℓ τ)) ρ' S_sym_ext ∗
        LeanDev.ITree.Iris.wpMWithFail M Φ_fail (k_r ρ') Φ := by
  have hfind_v := State.findSharedLoanVal?_of_lookup_loanShr (hwf.uniqueLoanShr ℓ) hlook (hwf.wf.allUniqueAbs.uniqueAbsIn h)
  have hcls_l : Ω_l.containsLoanShr ℓ := by
    rcases (State.findSharedLoanVal?_eq_some_iff (hwf.uniqueLoanShr ℓ)).mp hfind_v with
      ⟨id₀, z₀, hg₀, hfz⟩ | ⟨A₀, hA₀, z₀, hz₀, hfz⟩
    · refine .inl ⟨id₀, z₀, hg₀, ?_⟩
      cases hc : z₀.containsLoanShr ℓ with
      | true => rfl
      | false => rw [findSharedLoan?_eq_none_of_contains_false_lift hc] at hfz; cases hfz
    · refine .inr ⟨A₀, hA₀, List.any_eq_true.mpr ⟨z₀, hz₀, ?_⟩⟩
      cases hc : z₀.containsLoanShr ℓ with
      | true => rfl
      | false => rw [findSharedLoan?_eq_none_of_contains_false_lift hc] at hfz; cases hfz
  have hcs_st : ∀ ℓ', (Ω_l.set (.unnamed u) (.borrowShr ℓ τ)).containsLoanShr ℓ' → Ω_l.containsLoanShr ℓ' := by
    rintro ℓ' (⟨id', w', hg', hc'⟩ | hA)
    · by_cases hid' : id' = .unnamed u
      · subst hid'; rw [State.set_self] at hg'; cases hg'; cases hc'
      · rw [State.set_ne _ _ hid'] at hg'; exact .inl ⟨id', w', hg', hc'⟩
    · exact .inr hA
  iintro Hframe Hwp
  icases OwnStateNestedBaseFrameAt.destr $$ Hframe with
    ⟨%L, %S, %S_sym, %uMap, %fracsEnv, %loanFracsEnv, %fracsReq, %fracsOut,
      %f_pool, %ls_pool, %edges, %hExt, ⟨%hp, %hedges⟩, Henv, Habs, Hpool, Hsb⟩
  rcases hp with ⟨hnd, hsb_nd, hsb_some, hproj_some, hls_nd, hcov, hpool_res, hshr_e, hshr_a,
    hqt, hS, hval, hagree, hL_ext, hS_ext, hdag⟩
  obtain ⟨u_pl, hv_s, hSℓ, _, hm_v⟩ := hval ℓ v hfind_v
  have hq_none : qTargets ℓ = none := by
    cases hq : qTargets ℓ with
    | none => rfl
    | some q => exact False.elim ((hqt ℓ q hq).2.1 hcls_l)
  have hev_v : EvalValData Ω_l ρ.vars v (some hv_s) := by
    obtain ⟨w_s, hfw, hew⟩ := hagree ℓ u_pl hv_s hq_none hSℓ
    rw [hfind_v] at hfw; cases hfw; exact hew
  icases (freshSharedBorrow_eval_eq_ret hlook he hev_v hSℓ) $$ Henv with ⟨Henv, %hfv_ret⟩
  irevert Hwp
  dsimp only [LeanDev.ITree.Iris.wpMWithFail]
  rw [hfv_ret, LeanDev.ITree.bind_ret]
  iintro Hwp
  icases (shrTokBag_split_half_pos γt L S (hpool_res ℓ hcls_l) hls_nd hcov) $$ Hpool with
    ⟨%q, %hf_q, Htok, Hpool'⟩
  let ρ' := ρ.setVar (.anon u) hv_s
  have hρ_sym : ∀ σ, ρ'.vars.lookup? (.sym σ) = ρ.vars.lookup? (.sym σ) := fun σ => by
    simp [ρ', SemEnv.setVar, DataEnv.lookup?_set]
  have hwf' := hwf.preserves_freshSharedBorrow (ρ' := ρ') hlook hfresh he hty hρ_sym
  have hfind_st : ∀ ℓ', (Ω_l.set (.unnamed u) (.borrowShr ℓ τ)).findSharedLoanVal? ℓ' =
      Ω_l.findSharedLoanVal? ℓ' := by
    intro ℓ'; apply Option.ext; intro w_s
    rw [State.findSharedLoanVal?_eq_some_iff (hwf'.uniqueLoanShr ℓ'),
      State.findSharedLoanVal?_eq_some_iff (hwf.uniqueLoanShr ℓ')]
    constructor <;> rintro (⟨id', z', hg', hfz⟩ | hA)
    · by_cases hid' : id' = .unnamed u
      · subst hid'; rw [State.set_self] at hg'; cases hg'; cases hfz
      · rw [State.set_ne _ _ hid'] at hg'; exact .inl ⟨id', z', hg', hfz⟩
    · exact .inr hA
    · have hne : id' ≠ .unnamed u := fun heq => by subst heq; rw [hfresh] at hg'; cases hg'
      exact .inl ⟨id', z', by rw [State.set_ne _ _ hne]; exact hg', hfz⟩
    · exact .inr hA
  let uMap' : Unnamed → Option LLBC.Unnamed := fun u' => if u' == u then none else uMap u'
  let f_pool' : FracMap := fun ℓ' => if ℓ' == ℓ then some q.half.toShrFrac else f_pool ℓ'
  let fracs' : Ident → FracMap := fun id' => if id' == .unnamed u then FracMap.single ℓ q.half.toShrFrac else fracsEnv id'
  let loanFracs' : Ident → FracMap := fun id' => if id' == .unnamed u then FracMap.empty else loanFracsEnv id'
  have hft_eq : ∀ ℓ',
      f_pool'.add ((foldEnvFrac (Ω_l.set (.unnamed u) (.borrowShr ℓ τ)).env fracs').add
        (foldAbsFrac Ω_l.abs fracsOut)) ℓ' =
      f_pool.add ((foldEnvFrac Ω_l.env fracsEnv).add (foldAbsFrac Ω_l.abs fracsOut)) ℓ' := by
    intro ℓ'
    have hfe : foldEnvFrac (Ω_l.set (.unnamed u) (.borrowShr ℓ τ)).env fracs' =
        FracMap.add (FracMap.single ℓ q.half.toShrFrac) (foldEnvFrac Ω_l.env fracsEnv) :=
      foldEnvFrac_set_of_none_lift fracsEnv (FracMap.single ℓ q.half.toShrFrac) hfresh
    dsimp only [FracMap.add]; rw [hfe]
    dsimp only [FracMap.add, f_pool', FracMap.single]
    by_cases heq : ℓ' = ℓ
    · subst heq; simp only [beq_self_eq_true, ↓reduceIte, hf_q]
      rw [optQpAdd_assoc (some q.half.toShrFrac), ← optQpAdd_assoc (some q.half.toShrFrac) (some q.half.toShrFrac)]
      simp [optQpAdd]
    · simp only [beq_false_of_ne heq, Bool.false_eq_true, ↓reduceIte, optQpAdd_none_left]
  have hfl_eq : foldEnvFrac (Ω_l.set (.unnamed u) (.borrowShr ℓ τ)).env loanFracs' =
      foldEnvFrac Ω_l.env loanFracsEnv := by
    rw [foldEnvFrac_set_of_none_lift loanFracsEnv FracMap.empty hfresh, FracMap.empty_add]
  have hsb_perm : (stateValSymBs (Ω_l.set (.unnamed u) (.borrowShr ℓ τ))).Perm (stateValSymBs Ω_l) := by
    dsimp only [stateValSymBs, State.set]
    have h1 := stateEnvSymBs_insert (v := Val.borrowShr ℓ τ) hfresh
    rw [show valAllSymBs (.borrowShr ℓ τ) = [] from rfl, List.nil_append] at h1
    exact List.Perm.append_right _ h1
  ihave Hvf := (ownValLoanFrac_of_optShrTok_lift (ρ := ρ'.vars) (S_sym := S_sym) τ ⟨u_pl, hSℓ⟩) $$ Htok
  ihave Hw : OwnIdEntry (GF := GF) γt L S S_sym ρ'.vars uMap' bMap fracs' loanFracs' (.unnamed u) (.borrowShr ℓ τ) $$
      [Hvf]
  · iapply (OwnIdEntry_equiv (.unnamed u) (.borrowShr ℓ τ)).mpr
    iexists (LLBC.Val.borrowShr (L ℓ)), hv_s
    isplitl []
    · ipureintro
      exact ⟨trivial, fun _ => rfl, fun _ => by simp [ρ', SemEnv.setVar, DataEnv.lookup?_set]⟩
    · isplitl []; · simp only [uMap', idRtLoc?, beq_self_eq_true, ↓reduceIte, Option.map_none, optPointsToLoc]; iempintro
      · simp only [fracs', loanFracs', beq_self_eq_true, ↓reduceIte]
        iexact Hvf
  have hmono_env : ∀ {id' w'}, Ω_l id' = some w' →
      OwnIdEntry (GF := GF) γt L S S_sym ρ.vars uMap bMap fracsEnv loanFracsEnv id' w' ⊢
      OwnIdEntry γt L S S_sym ρ'.vars uMap' bMap fracs' loanFracs' id' w' := by
    intro id' w' hg'
    have hne : id' ≠ .unnamed u := fun he => by subst he; rw [hfresh] at hg'; cases hg'
    have h1 := OwnIdEntry.congr_env (GF := GF) (γt := γt) (L := L) (S := S) (S_sym := S_sym)
      (uMap := uMap) (bMap := bMap) (fracsEnv := fracsEnv) (loanFracsEnv := loanFracsEnv)
      (id := id') (v := w')
      (fun _ => by
        simp only [ρ', SemEnv.setVar, DataEnv.lookup?_set]
        split
        · rename_i heq; cases id' <;> simp [identKey] at heq; exact absurd (congrArg Ident.unnamed heq) hne
        · rfl)
      fun σ _ => (hρ_sym σ).symm
    have h2 := OwnIdEntry.congr_uMap (GF := GF) (γt := γt) (L := L) (S := S) (S_sym := S_sym)
      (ρ := ρ'.vars) (bMap := bMap) (fracsEnv := fracsEnv) (loanFracsEnv := loanFracsEnv)
      (id := id') (v := w') (uMap := uMap) (uMap' := uMap')
      fun u' he => by
        have hne_u : u' ≠ u := fun h => hne (he.trans (congrArg Ident.unnamed h))
        simp [uMap', hne_u]
    have h3 := OwnIdEntry.congr_frac (GF := GF) (γt := γt) (L := L) (S := S) (S_sym := S_sym)
      (ρ := ρ'.vars) (uMap := uMap') (bMap := bMap) (id := id') (v := w')
      (fracs := fracsEnv) (fracs' := fracs') (loanFracs := loanFracsEnv) (loanFracs' := loanFracs')
      (by simp [fracs', hne]) (by simp [loanFracs', hne])
    exact (h1.trans h2).trans h3
  have hedges' : HandoffEdgesWF (Ω_l.set (.unnamed u) (.borrowShr ℓ τ)) edges := hedges
  imodintro; iexists ρ'
  isplitl []; · ipureintro; exact hwf'
  isplitr [Hwp]
  · dsimp only [OwnStateNestedBaseFrameAt]
    iexists L, S, S_sym, uMap', fracs', loanFracs', fracsReq, fracsOut, f_pool', ls_pool
    isplitl []
    · ipureintro; exact extSymCtxPin_set_lift hExt fun _ _ _ => rfl
    dsimp only [OwnStateNested]
    iexists edges
    isplitl []
    · ipureintro
      have h_abs_eq : (Ω_l.set (.unnamed u) (.borrowShr ℓ τ)).abs = Ω_l.abs := rfl
      refine ⟨⟨hnd, hsb_perm.nodup_iff.mpr hsb_nd, fun σ hm => hsb_some σ (hsb_perm.subset hm),
        hproj_some, hls_nd,
        fun ℓ' hs => hcov ℓ' (by
          dsimp only [f_pool'] at hs; split at hs
          · rename_i heq; rw [beq_iff_eq.mp heq, hf_q]; rfl
          · exact hs),
        fun ℓ' hc => by
          have hc' := hcs_st ℓ' hc
          dsimp only [f_pool']; split
          · exact optFracIsPos_iff.mpr ⟨q.half, rfl⟩
          · exact hpool_res ℓ' hc',
        fun ℓ' ⟨id', w', hg', hcs⟩ => by
          rw [h_abs_eq, hft_eq, hfl_eq]
          by_cases hid' : id' = .unnamed u
          · subst hid'; rw [State.set_self] at hg'; cases hg'; cases hcs
          · rw [State.set_ne _ _ hid'] at hg'; exact hshr_e ℓ' ⟨id', w', hg', hcs⟩,
        fun ℓ' B hB hc' => by rw [h_abs_eq, hft_eq]; exact hshr_a ℓ' B hB hc',
        fun ℓ' q' hq' => by
          obtain ⟨hbor, hnoc, hft⟩ := hqt ℓ' q' hq'
          rw [h_abs_eq, hft_eq]
          exact ⟨hbor.imp (fun ⟨id', z', hg', hc'⟩ => by
            have hne : id' ≠ .unnamed u := fun he => by subst he; rw [hfresh] at hg'; cases hg'
            exact ⟨id', z', by rw [State.set_ne _ _ hne]; exact hg', hc'⟩) id,
            fun hc' => hnoc (hcs_st ℓ' hc'), hft⟩,
        fun ℓ' hs => by rw [h_abs_eq, hft_eq] at hs; exact hS ℓ' hs,
        fun ℓ' v_s hfs => by
          rw [hfind_st ℓ'] at hfs
          obtain ⟨u_pl₀, hv_s₀, hS₀, hns₀, hm₀⟩ := hval ℓ' v_s hfs
          exact ⟨u_pl₀, hv_s₀, hS₀, hns₀, hm₀.congr_env fun σ _ => (hρ_sym σ).symm⟩,
        (hagree.congr_env fun σ _ => (hρ_sym σ).symm).congr_state
          (fun ℓ' _ _ => hfind_st ℓ') (fun ℓ' _ => hfind_st ℓ'),
        fun ℓ' ℓ_pl hLe => by
          obtain ⟨hcl, hnshr, hnmut, hLeq⟩ := hL_ext ℓ' ℓ_pl hLe
          exact ⟨hcl.imp (fun ⟨id', z', hg', hc'⟩ => by
            have hne : id' ≠ .unnamed u := fun he => by subst he; rw [hfresh] at hg'; cases hg'
            exact ⟨id', z', by rw [State.set_ne _ _ hne]; exact hg', hc'⟩) id,
            fun hc' => hnshr (hcs_st ℓ' hc'),
            fun hc' => hnmut (by
              rcases hc' with ⟨id', z', hg', hc_m⟩ | hA
              · by_cases hid' : id' = .unnamed u
                · subst hid'; rw [State.set_self] at hg'; cases hg'; cases hc_m
                · rw [State.set_ne _ _ hid'] at hg'; exact .inl ⟨id', z', hg', hc_m⟩
              · exact .inr hA),
            hLeq⟩,
        hS_ext, hdag⟩, hedges'⟩
    · isplitl [Henv Hw]
      · dsimp only [State.set]
        iapply (BI.BigSepM.bigSepM_insert hfresh).mpr
        isplitl [Hw]; · iexact Hw
        · iapply (BI.BigSepM.bigSepM_mono (M := StateF) hmono_env) $$ Henv
      isplitl [Habs]
      · dsimp only [State.set]
        iapply (OwnAbsListNested.congr_env (ρ := ρ) (ρ' := ρ') fun _ _ => rfl) $$ Habs
      isplitl [Hpool']
      · iexact Hpool'
      · iapply (symRawShrBagOf_perm hsb_perm).mpr
        iapply (symRawShrBagOf_congr_symCtx fun _ _ => rfl) $$ Hsb
  · iexact Hwp

private theorem val_containsLoanShr_of_update_loanShr_ne_lift {v_r v_r' v : Val} {vh : ValHole}
    {ℓ ℓ' : Loan} (hne : ℓ' ≠ ℓ) (hvl : v_r.lookup vh = some (.loanShr ℓ v))
    (hvu : v_r.update vh v = some v_r') (hc : v_r.containsLoanShr ℓ' = Bool.true) :
    v_r'.containsLoanShr ℓ' = Bool.true := by
  have heq : (Val.loanShr ℓ v).containsLoanShr ℓ' = v.containsLoanShr ℓ' := by
    simp [Val.containsLoanShr, hne]
  exact (val_containsLoanShr_of_update_lift hvl hvu heq.symm).trans hc

private theorem val_exists_findSharedLoan?_of_containsLoanShr_lift {ℓ : Loan} :
    ∀ (z : Val), z.containsLoanShr ℓ = Bool.true → ∃ w, z.findSharedLoan? ℓ = some w
  | .loanShr ℓ₀ u, h => by
    simp only [Val.findSharedLoan?]
    by_cases hℓ : (ℓ₀ == ℓ) = Bool.true
    · simp only [hℓ, ↓reduceIte]; exact ⟨u, rfl⟩
    · have hℓf : (ℓ₀ == ℓ) = Bool.false := Bool.eq_false_iff.mpr hℓ
      have hne : ℓ₀ ≠ ℓ := fun he => hℓ (beq_iff_eq.mpr he)
      have hc : u.containsLoanShr ℓ = Bool.true := by
        simp only [Val.containsLoanShr, Bool.or_eq_true] at h
        rcases h with h0 | h1
        · exact absurd (beq_iff_eq.mpr (beq_iff_eq.mp h0).symm) hℓ
        · exact h1
      simp only [hℓf, Bool.false_eq_true, ↓reduceIte]
      exact val_exists_findSharedLoan?_of_containsLoanShr_lift u hc
  | .left u _, h | .right u _, h | .borrowMut _ u, h =>
    val_exists_findSharedLoan?_of_containsLoanShr_lift u (by simpa [Val.containsLoanShr] using h)
  | .pair u₀ u₁, h => by
    simp only [Val.containsLoanShr, Bool.or_eq_true] at h
    simp only [Val.findSharedLoan?]
    cases h0 : u₀.findSharedLoan? ℓ with
    | some w => exact ⟨w, rfl⟩
    | none =>
      rcases h with ha | hb
      · obtain ⟨w, hw⟩ := val_exists_findSharedLoan?_of_containsLoanShr_lift u₀ ha
        rw [hw] at h0; cases h0
      · exact val_exists_findSharedLoan?_of_containsLoanShr_lift u₁ hb
  | .lit _, h | .rawPtr _ _ _, h | .bot _, h | .loanMut _ _, h
  | .borrowShr _ _, h | .borrowRes _ _, h | .sym _ _, h | .symB _ _, h | .ignored _, h => by
    simp [Val.containsLoanShr] at h

private theorem val_containsLoanShr_sub_of_findSharedLoan?_lift {v w : Val} {ℓ' ℓ : Loan}
    (hf : v.findSharedLoan? ℓ' = some w) (hc : w.containsLoanShr ℓ = Bool.true) :
    v.containsLoanShr ℓ = Bool.true := by
  induction v generalizing w with
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _
  | sym _ _ | symB _ _ | ignored _ => cases hf
  | left u _ ih | right u _ ih | borrowMut _ u ih =>
    simpa [Val.containsLoanShr] using ih hf hc
  | loanShr ℓ₀ u ih =>
    simp only [Val.findSharedLoan?] at hf
    by_cases hℓ : (ℓ₀ == ℓ') = Bool.true
    · simp only [hℓ, ↓reduceIte, Option.some.injEq] at hf; subst hf
      simp only [Val.containsLoanShr, Bool.or_eq_true]; exact .inr hc
    · have hℓf : (ℓ₀ == ℓ') = Bool.false := Bool.eq_false_iff.mpr hℓ
      simp only [hℓf, Bool.false_eq_true, ↓reduceIte] at hf
      simp only [Val.containsLoanShr, Bool.or_eq_true]; exact .inr (ih hf hc)
  | pair v₀ v₁ ih₀ ih₁ =>
    simp only [Val.findSharedLoan?] at hf
    cases h0 : v₀.findSharedLoan? ℓ' with
    | some w₀ =>
      rw [h0] at hf; injection hf with hEq; subst hEq
      simp only [Val.containsLoanShr, Bool.or_eq_true]; exact .inl (ih₀ h0 hc)
    | none =>
      rw [h0] at hf; change v₁.findSharedLoan? ℓ' = some w at hf
      simp only [Val.containsLoanShr, Bool.or_eq_true]; exact .inr (ih₁ hf hc)

private theorem val_findSharedLoan?_of_endLoanShr_lift {ℓ ℓ' : Loan} {v : Val}
    (hne : ℓ' ≠ ℓ) : ∀ {z z' w_s : Val} {vh : ValHole},
      z.lookup vh = some (.loanShr ℓ v) → z.update vh v = some z' →
      z.findSharedLoan? ℓ' = some w_s →
      z'.findSharedLoan? ℓ' = some w_s ∨
        ∃ vh' w_s', w_s.lookup vh' = some (.loanShr ℓ v) ∧ w_s.update vh' v = some w_s' ∧
          z'.findSharedLoan? ℓ' = some w_s' := by
  intro z
  induction z with
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _
  | sym _ _ | symB _ _ | ignored _ =>
    intro z' w_s vh hlk _ hfz
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, _, rfl⟩
    · cases hlk
    · cases hfz
  | left z₀ τ' ih =>
    intro z' w_s vh hlk hupd hfz
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · cases hlk
    · rw [Val.lookup_prepend] at hlk; rw [Val.update_prepend] at hupd
      cases δ₀ <;> simp only [Val.lookup, Option.map_eq_some_iff] at hlk hupd <;> try contradiction
      rcases hupd with ⟨z₀', hup, rfl⟩
      simpa [Val.findSharedLoan?] using ih hlk hup hfz
  | right z₀ τ' ih =>
    intro z' w_s vh hlk hupd hfz
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · cases hlk
    · rw [Val.lookup_prepend] at hlk; rw [Val.update_prepend] at hupd
      cases δ₀ <;> simp only [Val.lookup, Option.map_eq_some_iff] at hlk hupd <;> try contradiction
      rcases hupd with ⟨z₀', hup, rfl⟩
      simpa [Val.findSharedLoan?] using ih hlk hup hfz
  | borrowMut _ z₀ ih =>
    intro z' w_s vh hlk hupd hfz
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · cases hlk
    · rw [Val.lookup_prepend] at hlk; rw [Val.update_prepend] at hupd
      cases δ₀ <;> simp only [Val.lookup, Option.map_eq_some_iff] at hlk hupd <;> try contradiction
      rcases hupd with ⟨z₀', hup, rfl⟩
      simpa [Val.findSharedLoan?] using ih hlk hup hfz
  | loanShr ℓ₀ z₀ ih =>
    intro z' w_s vh hlk hupd hfz
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · cases hlk; cases hupd
      simp only [Val.findSharedLoan?, beq_false_of_ne hne.symm, Bool.false_eq_true, ↓reduceIte] at hfz
      exact .inl hfz
    · rw [Val.lookup_prepend] at hlk; rw [Val.update_prepend] at hupd
      cases δ₀ <;> simp only [Val.lookup, Option.map_eq_some_iff] at hlk hupd <;> try contradiction
      rcases hupd with ⟨z₀', hup, rfl⟩
      simp only [Val.findSharedLoan?] at hfz ⊢
      by_cases hℓ : (ℓ₀ == ℓ') = Bool.true
      · simp only [hℓ, ↓reduceIte, Option.some.injEq] at hfz ⊢; subst hfz
        exact .inr ⟨vh', z₀', hlk, hup, rfl⟩
      · have hℓf : (ℓ₀ == ℓ') = Bool.false := Bool.eq_false_iff.mpr hℓ
        simp only [hℓf, Bool.false_eq_true, ↓reduceIte] at hfz ⊢
        exact ih hlk hup hfz
  | pair z₀ z₁ ih₀ ih₁ =>
    intro z' w_s vh hlk hupd hfz
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · cases hlk
    · rw [Val.lookup_prepend] at hlk; rw [Val.update_prepend] at hupd
      cases δ₀ <;> simp only [Val.lookup, Option.map_eq_some_iff] at hlk hupd <;> try contradiction
      · rcases hupd with ⟨z₀', hup, rfl⟩
        simp only [Val.findSharedLoan?] at hfz ⊢
        cases h0 : z₀.findSharedLoan? ℓ' with
        | some w₀ =>
          rw [h0] at hfz; cases hfz
          rcases ih₀ hlk hup h0 with h0' | ⟨vh'', w₀', hlk'', hup'', h0'⟩
          · rw [h0']; exact .inl rfl
          · rw [h0']; exact .inr ⟨vh'', w₀', hlk'', hup'', rfl⟩
        | none =>
          rw [h0] at hfz
          cases h0' : z₀'.findSharedLoan? ℓ' with
          | none => exact .inl hfz
          | some w₀' =>
            exfalso
            have hc' := val_containsLoanShr_of_findSharedLoan? h0'
            have heq_f : z₀.findSharedLoan? ℓ' = none := h0
            cases hc0 : z₀.containsLoanShr ℓ' with
            | true =>
              obtain ⟨w, hw⟩ := val_exists_findSharedLoan?_of_containsLoanShr_lift z₀ hc0
              rw [hw] at heq_f; cases heq_f
            | false =>
              rcases containsLoanShr_of_val_update hup hc' with h0c | h1c
              · rw [h0c] at hc0; cases hc0
              · have h1c' : (Val.loanShr ℓ v).containsLoanShr ℓ' = Bool.true := by
                  simp only [Val.containsLoanShr, Bool.or_eq_true]; exact .inr h1c
                have h1c'' := val_containsLoanShr_of_lookup_lift hlk h1c'
                rw [h1c''] at hc0; cases hc0
      · rcases hupd with ⟨z₁', hup, rfl⟩
        simp only [Val.findSharedLoan?] at hfz ⊢
        cases h0 : z₀.findSharedLoan? ℓ' with
        | some w₀ => rw [h0] at hfz; cases hfz; exact .inl rfl
        | none => rw [h0] at hfz; exact ih₁ hlk hup hfz

private theorem evalVal_of_update_endLoanShr_lift {Ω_l Ω_r : State} {ρ : DataEnv} {ℓ : Loan} {v : Val}
    (hstep : ∀ ℓ' w_s, ℓ' ≠ ℓ → Ω_l.findSharedLoanVal? ℓ' = some w_s →
      Ω_r.findSharedLoanVal? ℓ' = some w_s ∨
        ∃ vh' w_s', w_s.lookup vh' = some (.loanShr ℓ v) ∧ w_s.update vh' v = some w_s' ∧
          Ω_r.findSharedLoanVal? ℓ' = some w_s')
    (hglob : ∀ ℓ' w_s, Ω_l.findSharedLoanVal? ℓ' = some w_s → w_s.containsBorrowShrRes ℓ = Bool.false) :
    ∀ {z hv?}, EvalValData Ω_l ρ z hv? → z.containsBorrowShrRes ℓ = Bool.false →
      EvalValData Ω_r ρ z hv? ∧
        ∀ vh' z', z.lookup vh' = some (.loanShr ℓ v) → z.update vh' v = some z' →
          EvalValData Ω_r ρ z' hv? := by
  intro z hv? hev
  induction hev with
  | lit l =>
    intro _; refine ⟨.lit l, fun vh' z' hl _ => ?_⟩
    rcases Hole.ValHole.cases_head vh' with rfl | ⟨δ₀, _, rfl⟩
    · cases hl
    · rw [Val.lookup_prepend] at hl; cases δ₀ <;> cases hl
  | rawPtr bi off τ =>
    intro _; refine ⟨.rawPtr bi off τ, fun vh' z' hl _ => ?_⟩
    rcases Hole.ValHole.cases_head vh' with rfl | ⟨δ₀, _, rfl⟩
    · cases hl
    · rw [Val.lookup_prepend] at hl; cases δ₀ <;> cases hl
  | sym σ τ =>
    intro _; refine ⟨.sym σ τ, fun vh' z' hl _ => ?_⟩
    rcases Hole.ValHole.cases_head vh' with rfl | ⟨δ₀, _, rfl⟩
    · cases hl
    · rw [Val.lookup_prepend] at hl; cases δ₀ <;> cases hl
  | symB σ τ =>
    intro _; refine ⟨.symB σ τ, fun vh' z' hl _ => ?_⟩
    rcases Hole.ValHole.cases_head vh' with rfl | ⟨δ₀, _, rfl⟩
    · cases hl
    · rw [Val.lookup_prepend] at hl; cases δ₀ <;> cases hl
  | bot τ =>
    intro _; refine ⟨.bot τ, fun vh' z' hl _ => ?_⟩
    rcases Hole.ValHole.cases_head vh' with rfl | ⟨δ₀, _, rfl⟩
    · cases hl
    · rw [Val.lookup_prepend] at hl; cases δ₀ <;> cases hl
  | loanMut ℓ' τ' =>
    intro _; refine ⟨.loanMut ℓ' τ', fun vh' z' hl _ => ?_⟩
    rcases Hole.ValHole.cases_head vh' with rfl | ⟨δ₀, _, rfl⟩
    · cases hl
    · rw [Val.lookup_prepend] at hl; cases δ₀ <;> cases hl
  | ignored τ' =>
    intro _; refine ⟨.ignored τ', fun vh' z' hl _ => ?_⟩
    rcases Hole.ValHole.cases_head vh' with rfl | ⟨δ₀, _, rfl⟩
    · cases hl
    · rw [Val.lookup_prepend] at hl; cases δ₀ <;> cases hl
  | pair _ _ ih₀ ih₁ =>
    intro hcb
    simp only [Val.containsBorrowShrRes, Bool.or_eq_false_iff] at hcb
    obtain ⟨h0a, h0b⟩ := ih₀ hcb.1
    obtain ⟨h1a, h1b⟩ := ih₁ hcb.2
    refine ⟨.pair h0a h1a, fun vh' z' hl hu => ?_⟩
    rcases Hole.ValHole.cases_head vh' with rfl | ⟨δ₀, vh'', rfl⟩
    · cases hl
    · rw [Val.lookup_prepend] at hl; rw [Val.update_prepend] at hu
      cases δ₀ <;> simp only [Val.lookup, Option.map_eq_some_iff] at hl hu <;> try contradiction
      · rcases hu with ⟨z₀', hup, rfl⟩; exact .pair (h0b vh'' z₀' hl hup) h1a
      · rcases hu with ⟨z₁', hup, rfl⟩; exact .pair h0a (h1b vh'' z₁' hl hup)
  | left τ' _ ih =>
    intro hcb; obtain ⟨ha, hb⟩ := ih hcb
    refine ⟨.left τ' ha, fun vh' z' hl hu => ?_⟩
    rcases Hole.ValHole.cases_head vh' with rfl | ⟨δ₀, vh'', rfl⟩
    · cases hl
    · rw [Val.lookup_prepend] at hl; rw [Val.update_prepend] at hu
      cases δ₀ <;> simp only [Val.lookup, Option.map_eq_some_iff] at hl hu <;> try contradiction
      rcases hu with ⟨z₀', hup, rfl⟩; exact .left τ' (hb vh'' z₀' hl hup)
  | right τ' _ ih =>
    intro hcb; obtain ⟨ha, hb⟩ := ih hcb
    refine ⟨.right τ' ha, fun vh' z' hl hu => ?_⟩
    rcases Hole.ValHole.cases_head vh' with rfl | ⟨δ₀, vh'', rfl⟩
    · cases hl
    · rw [Val.lookup_prepend] at hl; rw [Val.update_prepend] at hu
      cases δ₀ <;> simp only [Val.lookup, Option.map_eq_some_iff] at hl hu <;> try contradiction
      rcases hu with ⟨z₀', hup, rfl⟩; exact .right τ' (hb vh'' z₀' hl hup)
  | borrowMut ℓ' _ ih =>
    intro hcb; obtain ⟨ha, hb⟩ := ih hcb
    refine ⟨.borrowMut ℓ' ha, fun vh' z' hl hu => ?_⟩
    rcases Hole.ValHole.cases_head vh' with rfl | ⟨δ₀, vh'', rfl⟩
    · cases hl
    · rw [Val.lookup_prepend] at hl; rw [Val.update_prepend] at hu
      cases δ₀ <;> simp only [Val.lookup, Option.map_eq_some_iff] at hl hu <;> try contradiction
      rcases hu with ⟨z₀', hup, rfl⟩; exact .borrowMut ℓ' (hb vh'' z₀' hl hup)
  | @loanShr ℓ' _ _ _ ih =>
    intro hcb; obtain ⟨ha, hb⟩ := ih hcb
    refine ⟨.loanShr ℓ' ha, fun vh' z' hl hu => ?_⟩
    rcases Hole.ValHole.cases_head vh' with rfl | ⟨δ₀, vh'', rfl⟩
    · cases hl; cases hu; exact ha
    · rw [Val.lookup_prepend] at hl; rw [Val.update_prepend] at hu
      cases δ₀ <;> simp only [Val.lookup, Option.map_eq_some_iff] at hl hu <;> try contradiction
      rcases hu with ⟨z₀', hup, rfl⟩; exact .loanShr ℓ' (hb vh'' z₀' hl hup)
  | @borrowShr ℓ' τ' w_s hv'? hfw _ ih =>
    intro hcb
    have hne : ℓ' ≠ ℓ := fun he => by subst he; simp [Val.containsBorrowShrRes] at hcb
    obtain ⟨ha, hb⟩ := ih (hglob ℓ' w_s hfw)
    have hev' : EvalVal Ω_r ρ (.borrowShr ℓ' τ') hv'? := by
      rcases hstep ℓ' w_s hne hfw with hfw' | ⟨vh'', w_s', hl', hu', hfw'⟩
      · exact .borrowShr τ' hfw' ha
      · exact .borrowShr τ' hfw' (hb vh'' w_s' hl' hu')
    refine ⟨hev', fun vh' z' hl _ => ?_⟩
    rcases Hole.ValHole.cases_head vh' with rfl | ⟨δ₀, _, rfl⟩
    · cases hl
    · rw [Val.lookup_prepend] at hl; cases δ₀ <;> cases hl
  | @borrowRes ℓ' τ' w_s hv'? hfw _ ih =>
    intro hcb
    have hne : ℓ' ≠ ℓ := fun he => by subst he; simp [Val.containsBorrowShrRes] at hcb
    obtain ⟨ha, hb⟩ := ih (hglob ℓ' w_s hfw)
    have hev' : EvalVal Ω_r ρ (.borrowRes ℓ' τ') hv'? := by
      rcases hstep ℓ' w_s hne hfw with hfw' | ⟨vh'', w_s', hl', hu', hfw'⟩
      · exact .borrowRes τ' hfw' ha
      · exact .borrowRes τ' hfw' (hb vh'' w_s' hl' hu')
    refine ⟨hev', fun vh' z' hl _ => ?_⟩
    rcases Hole.ValHole.cases_head vh' with rfl | ⟨δ₀, _, rfl⟩
    · cases hl
    · rw [Val.lookup_prepend] at hl; cases δ₀ <;> cases hl

private theorem valMatchesLLBCShr_put_none_lift {L : Loan → LLBC.Loan} {S : ShrCtx}
    {S_sym : SymCtx} {ρ : DataEnv} {ℓ : Loan} :
    ∀ {z : Val} {u : LLBC.Val} {hv : DataVal},
      ValMatchesLLBCShr L S ρ z u hv S_sym →
      z.containsLoanShr ℓ = Bool.false →
      z.containsBorrowShrRes ℓ = Bool.false →
      ValMatchesLLBCShr L (S.put ℓ none) ρ z u hv S_sym
  | .loanShr ℓ' x, u, hv, ⟨hS, hm⟩, hl, hb => by
    simp only [Val.containsLoanShr, Bool.or_eq_false_iff] at hl
    have hne : ℓ' ≠ ℓ := fun he => by subst he; simp at hl
    exact ⟨by rw [ShrCtx.put_ne _ _ hne]; exact hS,
      valMatchesLLBCShr_put_none_lift hm hl.2 (by simpa [Val.containsBorrowShrRes] using hb)⟩
  | .pair a b, u, hv, ⟨u₀, u₁, h₀, h₁, hu, hhv, hm₀, hm₁⟩, hl, hb => by
    simp only [Val.containsLoanShr, Bool.or_eq_false_iff] at hl
    simp only [Val.containsBorrowShrRes, Bool.or_eq_false_iff] at hb
    exact ⟨u₀, u₁, h₀, h₁, hu, hhv,
      valMatchesLLBCShr_put_none_lift hm₀ hl.1 hb.1,
      valMatchesLLBCShr_put_none_lift hm₁ hl.2 hb.2⟩
  | .left a _, u, hv, ⟨u₀, τ', h₀, hu, hsz, hhv, hm⟩, hl, hb =>
    ⟨u₀, τ', h₀, hu, hsz, hhv, valMatchesLLBCShr_put_none_lift hm
      (by simpa [Val.containsLoanShr] using hl) (by simpa [Val.containsBorrowShrRes] using hb)⟩
  | .right a _, u, hv, ⟨u₀, τ', h₀, hu, hsz, hhv, hm⟩, hl, hb =>
    ⟨u₀, τ', h₀, hu, hsz, hhv, valMatchesLLBCShr_put_none_lift hm
      (by simpa [Val.containsLoanShr] using hl) (by simpa [Val.containsBorrowShrRes] using hb)⟩
  | .borrowMut _ a, u, hv, ⟨u₀, hu, hm⟩, hl, hb =>
    ⟨u₀, hu, valMatchesLLBCShr_put_none_lift hm
      (by simpa [Val.containsLoanShr] using hl) (by simpa [Val.containsBorrowShrRes] using hb)⟩
  | .borrowShr ℓ' _, u, hv, ⟨u_pl, hu, hS⟩, _, hb | .borrowRes ℓ' _, u, hv, ⟨u_pl, hu, hS⟩, _, hb => by
    have hne : ℓ' ≠ ℓ := fun he => by subst he; simp [Val.containsBorrowShrRes] at hb
    exact ⟨u_pl, hu, by rw [ShrCtx.put_ne _ _ hne]; exact hS⟩
  | .lit _, _, _, h, _, _ | .rawPtr _ _ _, _, _, h, _, _ | .bot _, _, _, h, _, _
  | .loanMut _ _, _, _, h, _, _ | .sym _ _, _, _, h, _, _ | .symB _ _, _, _, h, _, _
  | .ignored _, _, _, h, _, _ => h

private theorem valMatchesLLBCShr_of_update_endLoanShr_lift {L : Loan → LLBC.Loan} {S : ShrCtx}
    {S_sym : SymCtx} {ρ : DataEnv} {ℓ : Loan} {v : Val} :
    ∀ {z z' : Val} {vh : ValHole} {u : LLBC.Val} {hv : DataVal},
      ValMatchesLLBCShr L S ρ z u hv S_sym →
      z.containsBorrowShrRes ℓ = Bool.false →
      z.lookup vh = some (.loanShr ℓ v) →
      z.update vh v = some z' →
      z'.containsLoanShr ℓ = Bool.false →
      ValMatchesLLBCShr L (S.put ℓ none) ρ z' u hv S_sym := by
  intro z
  induction z with
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _
  | sym _ _ | symB _ _ | ignored _ =>
    intro z' vh u hv _ _ hlk _ _
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, _, rfl⟩
    · cases hlk
    · rw [Val.lookup_prepend] at hlk; cases δ₀ <;> cases hlk
  | loanShr ℓ' x ih =>
    intro z' vh u hv hm hb hlk hupd hfr
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · cases hlk; cases hupd
      exact valMatchesLLBCShr_put_none_lift hm.2 hfr (by simpa [Val.containsBorrowShrRes] using hb)
    · rw [Val.lookup_prepend] at hlk; rw [Val.update_prepend] at hupd
      cases δ₀ <;> simp only [Val.lookup, Option.map_eq_some_iff] at hlk hupd <;> try contradiction
      rcases hupd with ⟨x', hup, rfl⟩
      simp only [Val.containsLoanShr, Bool.or_eq_false_iff] at hfr
      have hne : ℓ' ≠ ℓ := fun he => by subst he; simp at hfr
      exact ⟨by rw [ShrCtx.put_ne _ _ hne]; exact hm.1,
        ih hm.2 (by simpa [Val.containsBorrowShrRes] using hb) hlk hup hfr.2⟩
  | pair z₀ z₁ ih₀ ih₁ =>
    intro z' vh u hv hm hb hlk hupd hfr
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · cases hlk
    · rw [Val.lookup_prepend] at hlk; rw [Val.update_prepend] at hupd
      rcases hm with ⟨u₀, u₁, h₀, h₁, rfl, rfl, hm₀, hm₁⟩
      simp only [Val.containsBorrowShrRes, Bool.or_eq_false_iff] at hb
      cases δ₀ <;> simp only [Val.lookup, Option.map_eq_some_iff] at hlk hupd <;> try contradiction
      · rcases hupd with ⟨z₀', hup, rfl⟩
        simp only [Val.containsLoanShr, Bool.or_eq_false_iff] at hfr
        exact ⟨u₀, u₁, h₀, h₁, rfl, rfl, ih₀ hm₀ hb.1 hlk hup hfr.1,
          valMatchesLLBCShr_put_none_lift hm₁ hfr.2 hb.2⟩
      · rcases hupd with ⟨z₁', hup, rfl⟩
        simp only [Val.containsLoanShr, Bool.or_eq_false_iff] at hfr
        exact ⟨u₀, u₁, h₀, h₁, rfl, rfl, valMatchesLLBCShr_put_none_lift hm₀ hfr.1 hb.1,
          ih₁ hm₁ hb.2 hlk hup hfr.2⟩
  | left z₀ τ' ih =>
    intro z' vh u hv hm hb hlk hupd hfr
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · cases hlk
    · rw [Val.lookup_prepend] at hlk; rw [Val.update_prepend] at hupd
      rcases hm with ⟨u₀, τ₀', h₀, rfl, hsz, rfl, hm₀⟩
      cases δ₀ <;> simp only [Val.lookup, Option.map_eq_some_iff] at hlk hupd <;> try contradiction
      rcases hupd with ⟨z₀', hup, rfl⟩
      exact ⟨u₀, τ₀', h₀, rfl, hsz, rfl, ih hm₀
        (by simpa [Val.containsBorrowShrRes] using hb) hlk hup
        (by simpa [Val.containsLoanShr] using hfr)⟩
  | right z₀ τ' ih =>
    intro z' vh u hv hm hb hlk hupd hfr
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · cases hlk
    · rw [Val.lookup_prepend] at hlk; rw [Val.update_prepend] at hupd
      rcases hm with ⟨u₀, τ₀', h₀, rfl, hsz, rfl, hm₀⟩
      cases δ₀ <;> simp only [Val.lookup, Option.map_eq_some_iff] at hlk hupd <;> try contradiction
      rcases hupd with ⟨z₀', hup, rfl⟩
      exact ⟨u₀, τ₀', h₀, rfl, hsz, rfl, ih hm₀
        (by simpa [Val.containsBorrowShrRes] using hb) hlk hup
        (by simpa [Val.containsLoanShr] using hfr)⟩
  | borrowMut ℓ' z₀ ih =>
    intro z' vh u hv hm hb hlk hupd hfr
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · cases hlk
    · rw [Val.lookup_prepend] at hlk; rw [Val.update_prepend] at hupd
      rcases hm with ⟨u₀, rfl, hm₀⟩
      cases δ₀ <;> simp only [Val.lookup, Option.map_eq_some_iff] at hlk hupd <;> try contradiction
      rcases hupd with ⟨z₀', hup, rfl⟩
      exact ⟨u₀, rfl, ih hm₀ (by simpa [Val.containsBorrowShrRes] using hb) hlk hup
        (by simpa [Val.containsLoanShr] using hfr)⟩

private theorem stripLoans_of_isPlainVal_lift {v : Val} (h : v.isPlainVal = Bool.true) :
    v.stripLoans = v := by
  cases v <;> simp [Val.isPlainVal] at h <;> rfl

private theorem containsLoanShr_false_of_isPlainVal_lift {v : Val} (h : v.isPlainVal = Bool.true)
    (ℓ : Loan) : v.containsLoanShr ℓ = Bool.false := by
  induction v <;> simp_all [Val.isPlainVal, Val.containsLoanShr]

private theorem containsBorrowShrRes_false_of_isPlainVal_lift {v : Val} (h : v.isPlainVal = Bool.true)
    (ℓ : Loan) : v.containsBorrowShrRes ℓ = Bool.false := by
  induction v <;> simp_all [Val.isPlainVal, Val.containsBorrowShrRes]

private theorem valHasNoLoanShr_of_isPlainVal_lift {v : Val} (h : v.isPlainVal = Bool.true) :
    valHasNoLoanShr v = Bool.true := by
  induction v <;> simp_all [Val.isPlainVal, valHasNoLoanShr]

private theorem val_activeBorrowMutTys_of_update_same_ty_lift {v_r v_r' u w : Val} {vh : ValHole}
    (hvl : v_r.lookup vh = some u) (hvu : v_r.update vh w = some v_r')
    (hty : w.ty = u.ty) (hw : activeBorrowMutTys w = activeBorrowMutTys u) :
    activeBorrowMutTys v_r' = activeBorrowMutTys v_r := by
  induction v_r generalizing vh v_r' with
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _
  | sym _ _ | symB _ _ | ignored _ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, _, rfl⟩
    · cases hvl; cases hvu; exact hw
    · rw [Val.lookup_prepend] at hvl; cases δ₀ <;> cases hvl
  | left z₀ τ' ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · cases hvl; cases hvu; exact hw
    · rw [Val.lookup_prepend] at hvl; rw [Val.update_prepend] at hvu
      cases δ₀ <;> simp only [Val.lookup, Option.map_eq_some_iff] at hvl hvu <;> try contradiction
      rcases hvu with ⟨z₀', hup, rfl⟩
      simpa [activeBorrowMutTys] using ih hvl hup
  | right z₀ τ' ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · cases hvl; cases hvu; exact hw
    · rw [Val.lookup_prepend] at hvl; rw [Val.update_prepend] at hvu
      cases δ₀ <;> simp only [Val.lookup, Option.map_eq_some_iff] at hvl hvu <;> try contradiction
      rcases hvu with ⟨z₀', hup, rfl⟩
      simpa [activeBorrowMutTys] using ih hvl hup
  | loanShr _ z₀ ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · cases hvl; cases hvu; exact hw
    · rw [Val.lookup_prepend] at hvl; rw [Val.update_prepend] at hvu
      cases δ₀ <;> simp only [Val.lookup, Option.map_eq_some_iff] at hvl hvu <;> try contradiction
      rcases hvu with ⟨z₀', hup, rfl⟩
      simpa [activeBorrowMutTys] using ih hvl hup
  | borrowMut ℓ' z₀ ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · cases hvl; cases hvu; exact hw
    · rw [Val.lookup_prepend] at hvl; rw [Val.update_prepend] at hvu
      cases δ₀ <;> simp only [Val.lookup, Option.map_eq_some_iff] at hvl hvu <;> try contradiction
      rcases hvu with ⟨z₀', hup, rfl⟩
      have htz := val_ty_update hvl hup hty
      rw [activeBorrowMutTys, activeBorrowMutTys, htz]
  | pair z₀ z₁ ih₀ ih₁ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · cases hvl; cases hvu; exact hw
    · rw [Val.lookup_prepend] at hvl; rw [Val.update_prepend] at hvu
      cases δ₀ <;> simp only [Val.lookup, Option.map_eq_some_iff] at hvl hvu <;> try contradiction
      · rcases hvu with ⟨z₀', hup, rfl⟩; simp [activeBorrowMutTys, ih₀ hvl hup]
      · rcases hvu with ⟨z₁', hup, rfl⟩; simp [activeBorrowMutTys, ih₁ hvl hup]

private theorem stateValSymBs_updateAbsVals_perm_lift {Ω : State} {A : RegionAbs} {idx : Nat}
    {v_r v_r' : Val} (hnd : Ω.AllUniqueAbs) (hfind : Ω.findAbs? A.absId = some A)
    (hidx : A.vals[idx]? = some v_r) (hp : (valAllSymBs v_r').Perm (valAllSymBs v_r)) :
    (stateValSymBs (Ω.updateAbsVals A.absId (A.vals.set idx v_r'))).Perm (stateValSymBs Ω) := by
  dsimp only [stateValSymBs, State.updateAbsVals]
  refine List.Perm.append_left _ ?_
  have hmemA := List.mem_of_find?_eq_some hfind
  clear hfind
  dsimp only [State.AllUniqueAbs] at hnd
  generalize Ω.abs = abs at hnd hmemA
  induction abs with
  | nil => cases hmemA
  | cons B Bs ih =>
    simp only [List.map_cons, List.nodup_cons] at hnd
    simp only [List.map_cons, List.flatMap_cons]
    rcases List.mem_cons.mp hmemA with rfl | hmem_tail
    · have htail : (Bs.map (fun C => if C.absId == A.absId then { C with vals := A.vals.set idx v_r' } else C)) = Bs :=
        (List.map_congr_left fun C hC => by
          have hne : C.absId ≠ A.absId := fun he => hnd.1 (he ▸ List.mem_map_of_mem hC)
          rw [beq_false_of_ne hne]; rfl).trans (List.map_id Bs)
      simp only [beq_self_eq_true, ↓reduceIte]
      rw [htail]
      exact List.Perm.append_right _ (list_set_flatMap_perm valAllSymBs hidx hp)
    · have hne : B.absId ≠ A.absId := fun he => hnd.1 (he ▸ List.mem_map_of_mem hmem_tail)
      simp only [beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte]
      exact List.Perm.append_left _ (ih hnd.2 hmem_tail)

private theorem evalHoleITree_insideAbs_false_lift {Eff : LeanDev.ITree.Effect} {h : Hole}
    {k : SemEnv Eff → LeanDev.ITree.ITree (LeanDev.ITree.BaseE ⊕ₑ Eff) DataVal}
    (he : evalHoleITree h = some k) : h.insideAbs = Bool.false := by
  induction h generalizing k with
  | id _ => rfl
  | abs _ _ => cases he
  | step h δ ih =>
    cases δ <;> dsimp [evalHoleITree, Option.map] at he <;>
      cases h1 : evalHoleITree h <;> rw [h1] at he
    all_goals first | exact ih h1 | cases he

private theorem state_containsSym_of_lookup_lift {Ω : State} {h : Hole} {u : Val} {σ : SymId}
    (hlook : Ω.lookup h = some u) (hc : u.containsSym σ = Bool.true) :
    Ω.containsSym σ := by
  induction h generalizing u with
  | id id => exact Or.inl ⟨id, u, hlook, hc⟩
  | abs absId idx =>
    simp only [State.lookup] at hlook
    cases hA : Ω.findAbs? absId with
    | none => rw [hA] at hlook; cases hlook
    | some A =>
      rw [hA] at hlook
      exact Or.inr ⟨A, List.mem_of_find?_eq_some hA, by
        simp only [RegionAbs.containsSym, RegionAbs.containsValsSym, Bool.or_eq_true, List.any_eq_true]
        exact .inl ⟨u, List.mem_of_getElem? hlook, hc⟩⟩
  | step h δ ih =>
    cases δ <;> simp only [State.lookup] at hlook <;>
      cases hp : Ω.lookup h with
      | none => rw [hp] at hlook; cases hlook
      | some v₀ =>
        rw [hp] at hlook
        cases v₀ <;> cases hlook
        exact ih hp (by simp only [Val.containsSym, Bool.or_eq_true]; first | exact hc | exact .inl hc | exact .inr hc)

private theorem valHasNoBorrowMutAndLoans_of_isPlainVal_lift {v : Val} (h : v.isPlainVal = Bool.true) :
    valHasNoBorrowMutAndLoans v = Bool.true := by
  induction v <;> simp_all [Val.isPlainVal, valHasNoBorrowMutAndLoans]

private theorem NestedReorgBaseWF.congr_env_sym_lift {Eff : LeanDev.ITree.Effect}
    {Ω : State} {ρ ρ' : SemEnv Eff} (hwf : NestedReorgBaseWF Ω ρ)
    (hρ : ∀ σ, ¬ Ω.FreshSym σ → ρ'.vars.lookup? (.sym σ) = ρ.vars.lookup? (.sym σ)) :
    NestedReorgBaseWF Ω ρ' :=
  { hwf with
    symWT := fun σ τ hc => by
      obtain ⟨hv, hget, hty⟩ := hwf.symWT σ τ hc
      have hcs : Ω.containsSym σ := by
        rcases hc with ⟨id, v, hg, hv'⟩ | ⟨A, hA, v, hv', hv''⟩
        · exact .inl ⟨id, v, hg, containsSym_of_valContainsSymWithTy hv'⟩
        · exact .inr ⟨A, hA, by
            simp only [RegionAbs.containsSym, RegionAbs.containsValsSym, Bool.or_eq_true, List.any_eq_true]
            exact .inl ⟨v, hv', containsSym_of_valContainsSymWithTy hv''⟩⟩
      exact ⟨hv, (hρ σ fun hf => hf hcs).trans hget, hty⟩ }

private theorem containsLoanMut_false_of_isPlainVal_lift {v : Val} (h : v.isPlainVal = Bool.true)
    (ℓ : Loan) : v.containsLoanMut ℓ = Bool.false := by
  induction v <;> simp_all [Val.isPlainVal, Val.containsLoanMut]

private theorem containsLoan_false_of_isPlainVal_lift {v : Val} (h : v.isPlainVal = Bool.true)
    (ℓ : Loan) : v.containsLoan ℓ = Bool.false := by
  induction v <;> simp_all [Val.isPlainVal, Val.containsLoan]

private theorem plainVal_no_refs_lift {v : Val} (h : v.isPlainVal = Bool.true) :
    activeLoanMutTys v = [] ∧ activeBorrowMutTys v = [] ∧ ∀ ℓ, v.containsBorrowShrRes ℓ = Bool.false := by
  induction v <;> simp_all [Val.isPlainVal, activeLoanMutTys, activeBorrowMutTys, Val.containsBorrowShrRes]

private theorem valMatchesLLBCShr_of_isPlainVal_lift {L : Loan → LLBC.Loan} {S : ShrCtx} {Ω : State}
    {ρ : DataEnv} {S_sym : SymCtx} {v : Val} {u_llbc : LLBC.Val} {hu : DataVal}
    (hp : v.isPlainVal = Bool.true) (hm : ValMatchesLLBCShr L S ρ v u_llbc hu S_sym) :
    EvalValData Ω ρ v (some hu) ∧ ShrPlainValTy v.ty u_llbc hu := by
  induction v generalizing u_llbc hu with
  | lit l =>
    rcases hm with ⟨rfl, rfl⟩; refine ⟨.lit l, ?_⟩; cases l <;> constructor
  | rawPtr bi off τ =>
    rcases hm with ⟨rfl, rfl⟩; exact ⟨.rawPtr bi off τ, .rawPtr bi off τ⟩
  | sym σ τ =>
    rcases hm with ⟨hρ, hp_ty, _⟩; exact ⟨by rw [← hρ]; exact .sym σ τ, hp_ty⟩
  | left z τ₁ ih =>
    rcases hm with ⟨u₀, τ₁', hv₀, rfl, hsz, rfl, hm₀⟩
    obtain ⟨hev₀, hp₀⟩ := ih hp hm₀; exact ⟨.left τ₁ hev₀, .left hp₀ hsz⟩
  | right z τ₀ ih =>
    rcases hm with ⟨u₀, τ₀', hv₀, rfl, hsz, rfl, hm₀⟩
    obtain ⟨hev₀, hp₀⟩ := ih hp hm₀; exact ⟨.right τ₀ hev₀, .right hp₀ hsz⟩
  | pair z₀ z₁ ih₀ ih₁ =>
    simp only [Val.isPlainVal, Bool.and_eq_true] at hp
    rcases hm with ⟨u₀, u₁, hv₀, hv₁, rfl, rfl, hm₀, hm₁⟩
    obtain ⟨hev₀, hp₀⟩ := ih₀ hp.1 hm₀; obtain ⟨hev₁, hp₁⟩ := ih₁ hp.2 hm₁
    exact ⟨.pair hev₀ hev₁, .pair hp₀ hp₁⟩
  | _ => simp [Val.isPlainVal] at hp

private theorem valMatchesLLBC_of_isPlainVal_lift {L : Loan → LLBC.Loan} {S : ShrCtx} {Ω : State}
    {ρ : DataEnv} {S_sym : SymCtx} {v : Val} {u_llbc : LLBC.Val} {hu : DataVal}
    (hp : v.isPlainVal = Bool.true) (hm : ValMatchesLLBCOwn L S ρ v u_llbc hu S_sym) :
    EvalValData Ω ρ v (some hu) ∧ OwnPlainValTy v.ty u_llbc hu := by
  induction v generalizing u_llbc hu with
  | lit l =>
    rcases hm with ⟨rfl, rfl⟩; refine ⟨.lit l, ?_⟩; cases l <;> constructor
  | rawPtr bi off τ =>
    rcases hm with ⟨rfl, rfl⟩; exact ⟨.rawPtr bi off τ, .rawPtr bi off τ⟩
  | sym σ τ =>
    rcases hm with ⟨hρ, hp_ty, _⟩; exact ⟨by rw [← hρ]; exact .sym σ τ, hp_ty⟩
  | left z τ₁ ih =>
    rcases hm with ⟨u₀, τ₁', hv₀, rfl, hsz, rfl, hm₀⟩
    obtain ⟨hev₀, hp₀⟩ := ih hp hm₀; exact ⟨.left τ₁ hev₀, .left hp₀ hsz⟩
  | right z τ₀ ih =>
    rcases hm with ⟨u₀, τ₀', hv₀, rfl, hsz, rfl, hm₀⟩
    obtain ⟨hev₀, hp₀⟩ := ih hp hm₀; exact ⟨.right τ₀ hev₀, .right hp₀ hsz⟩
  | pair z₀ z₁ ih₀ ih₁ =>
    simp only [Val.isPlainVal, Bool.and_eq_true] at hp
    rcases hm with ⟨u₀, u₁, hv₀, hv₁, rfl, rfl, hm₀, hm₁⟩
    obtain ⟨hev₀, hp₀⟩ := ih₀ hp.1 hm₀; obtain ⟨hev₁, hp₁⟩ := ih₁ hp.2 hm₁
    exact ⟨.pair hev₀ hev₁, .pair hp₀ hp₁⟩
  | _ => simp [Val.isPlainVal] at hp

private theorem valMatchesLLBCShr_to_sym_lift {L : Loan → LLBC.Loan} {S : ShrCtx} {Ω : State}
    {ρ' : DataEnv} {S_sym : SymCtx} {v : Val} {σ : SymId} {τ : Ty} {hv : DataVal}
    {u_llbc : LLBC.Val} {hu : DataVal}
    (hp : v.isPlainVal = Bool.true) (hty : v.ty = τ)
    (hρ_new : ρ'.lookup? (.sym σ) = some hv) (hev : EvalValData Ω ρ' v (some hv))
    (hm : ValMatchesLLBCShr L S ρ' v u_llbc hu S_sym) :
    ValMatchesLLBCShr L S ρ' (.sym σ τ) u_llbc hu S_sym := by
  obtain ⟨hev_u, hp_ty⟩ := valMatchesLLBCShr_of_isPlainVal_lift (Ω := Ω) hp hm
  have hdet : hu = hv := Option.some.inj (EvalValData.det hev_u hev)
  subst hdet; subst hty
  exact ⟨hρ_new, hp_ty, hp_ty.sizeof_eq⟩

private theorem evalHolePrevData?_of_dataValLookup_lift {ρ : DataEnv} {h : Hole} {id : Ident}
    {hv_root hu : DataVal} (hna : h.insideAbs = Bool.false) (hr : h.root = .id id)
    (hρ : ρ.lookup? (identKey id) = some hv_root)
    (hlk : dataValLookup? hv_root (holeToValHole h) = some hu) :
    evalHolePrevData? ρ h = some hu := by
  induction h generalizing hu with
  | id x =>
    dsimp only [Hole.root] at hr; cases hr
    dsimp only [holeToValHole, dataValLookup?] at hlk; cases hlk; exact hρ
  | abs _ _ => simp [Hole.insideAbs] at hna
  | step h δ ih =>
    cases δ <;>
      simp only [Hole.insideAbs, Hole.root, holeToValHole, evalHolePrevData?, dataValLookup?] at hna hr hlk ⊢
    all_goals first
      | exact ih hna hr hlk
      | (cases hprev : dataValLookup? hv_root (holeToValHole h) with
         | none => rw [hprev] at hlk; cases hlk
         | some w =>
           rw [ih hna hr hprev]; rw [hprev] at hlk
           cases w <;> simp_all [fstDataOpt, sndDataOpt, inlDataOpt, inrDataOpt])

private theorem holeOrValITree_eq_ret_of_isPlain_lift {Eff : LeanDev.ITree.Effect}
    {Ω : State} {ρ : SemEnv Eff} {h : Hole} {v : Val}
    {f_v : SemEnv Eff → LeanDev.ITree.ITree (LeanDev.ITree.BaseE ⊕ₑ Eff) DataVal} {hv : DataVal}
    (hlook : Ω.lookup h = some v) (hp : v.isPlainVal = Bool.true)
    (he : HoleOrValITree Ω h v f_v) (hev : EvalValData Ω ρ.vars v (some hv))
    (hprev : (∀ σ₀ τ₀, v ≠ .sym σ₀ τ₀) → h.insideAbs = Bool.false → evalHolePrevData? ρ.vars h = some hv) :
    f_v ρ = LeanDev.ITree.ITree.ret hv := by
  cases he with
  | noneHole _ htr_v => exact TranslateValITree_eq_ret_of_evalValData htr_v hev
  | someHole hsome =>
    refine holeToITreeState_eq_ret hsome ?_
    dsimp only [readHoleStateData?]
    rw [hlook, Option.map_some, stripLoans_of_isPlainVal_lift hp]
    cases v with
    | sym σ₀ τ₀ => exact (EvalValData.det hev (.sym σ₀ τ₀)).symm
    | bot _ | loanMut _ _ | borrowMut _ _ | loanShr _ _ | borrowShr _ _ | borrowRes _ _ | symB _ _ | ignored _ =>
      simp [Val.isPlainVal] at hp
    | lit _ | rawPtr _ _ _ | pair _ _ | left _ _ | right _ _ =>
      have hna : h.insideAbs = Bool.false := by
        dsimp only [holeToITreeState] at hsome
        rw [hlook, Option.map_some, stripLoans_of_isPlainVal_lift hp] at hsome
        exact evalHoleITree_insideAbs_false_lift hsome
      exact hprev (fun _ _ hc => by cases hc) hna

private theorem evalVal_congr_toSymbolic_lift {Ω_l Ω_r : State} {ρ ρ' : DataEnv}
    {v : Val} {σ : SymId} {τ : Ty} {hv : DataVal}
    (hp : v.isPlainVal = Bool.true)
    (hstep : ∀ ℓ' w_s, Ω_l.findSharedLoanVal? ℓ' = some w_s →
      Ω_r.findSharedLoanVal? ℓ' = some w_s ∨
        ∃ vh' w_s', w_s.lookup vh' = some v ∧ w_s.update vh' (.sym σ τ) = some w_s' ∧
          Ω_r.findSharedLoanVal? ℓ' = some w_s')
    (hρ_old : ∀ σ', σ' ≠ σ → ρ'.lookup? (.sym σ') = ρ.lookup? (.sym σ'))
    (hρ_new : ρ'.lookup? (.sym σ) = some hv)
    (hev_v : EvalValData Ω_l ρ v (some hv))
    (hno_sym_find : ∀ ℓ' w_s, Ω_l.findSharedLoanVal? ℓ' = some w_s → w_s.containsSym σ = Bool.false) :
    ∀ {z : Val} {hv? : Option DataVal}, z.containsSym σ = Bool.false → EvalValData Ω_l ρ z hv? →
      EvalValData Ω_r ρ' z hv? ∧
        (∀ vh' z', z.lookup vh' = some v → z.update vh' (.sym σ τ) = some z' → EvalValData Ω_r ρ' z' hv?) := by
  have hev_sym : EvalValData Ω_r ρ' (.sym σ τ) (some hv) := by rw [← hρ_new]; exact .sym σ τ
  intro z hv? hns hev
  induction hev with
  | lit l =>
    refine ⟨.lit l, fun vh' z' hl hu => ?_⟩
    rcases Hole.ValHole.cases_head vh' with rfl | ⟨δ₀, _, rfl⟩
    · cases hl; cases hu; cases (EvalValData.det (.lit l) hev_v); exact hev_sym
    · rw [Val.lookup_prepend] at hl; cases δ₀ <;> cases hl
  | rawPtr bi off τ₀ =>
    refine ⟨.rawPtr bi off τ₀, fun vh' z' hl hu => ?_⟩
    rcases Hole.ValHole.cases_head vh' with rfl | ⟨δ₀, _, rfl⟩
    · cases hl; cases hu; cases (EvalValData.det (.rawPtr bi off τ₀) hev_v); exact hev_sym
    · rw [Val.lookup_prepend] at hl; cases δ₀ <;> cases hl
  | sym σ' τ' =>
    have hne : σ' ≠ σ := fun he => by subst he; simp [Val.containsSym] at hns
    refine ⟨by rw [← hρ_old σ' hne]; exact .sym σ' τ', fun vh' z' hl hu => ?_⟩
    rcases Hole.ValHole.cases_head vh' with rfl | ⟨δ₀, _, rfl⟩
    · cases hl; cases hu; rw [EvalValData.det (.sym σ' τ') hev_v]; exact hev_sym
    · rw [Val.lookup_prepend] at hl; cases δ₀ <;> cases hl
  | symB σ' τ' =>
    have hne : σ' ≠ σ := fun he => by subst he; simp [Val.containsSym] at hns
    refine ⟨by rw [← hρ_old σ' hne]; exact .symB σ' τ', fun vh' z' hl hu => ?_⟩
    rcases Hole.ValHole.cases_head vh' with rfl | ⟨δ₀, _, rfl⟩
    · cases hl; simp [Val.isPlainVal] at hp
    · rw [Val.lookup_prepend] at hl; cases δ₀ <;> cases hl
  | bot τ' | loanMut _ τ' | ignored τ' =>
    refine ⟨by constructor, fun vh' z' hl hu => ?_⟩
    rcases Hole.ValHole.cases_head vh' with rfl | ⟨δ₀, _, rfl⟩
    · cases hl; simp [Val.isPlainVal] at hp
    · rw [Val.lookup_prepend] at hl; cases δ₀ <;> cases hl
  | @pair z₀ z₁ _ _ _ _ ih₀ ih₁ =>
    simp only [Val.containsSym, Bool.or_eq_false_iff] at hns
    obtain ⟨ih0a, ih0b⟩ := ih₀ hns.1; obtain ⟨ih1a, ih1b⟩ := ih₁ hns.2
    refine ⟨.pair ih0a ih1a, fun vh' z' hl hu => ?_⟩
    rcases Hole.ValHole.cases_head vh' with rfl | ⟨δ₀, vh'', rfl⟩
    · cases hl; cases hu; rw [EvalValData.det (.pair ‹_› ‹_›) hev_v]; exact hev_sym
    · rw [Val.lookup_prepend] at hl; rw [Val.update_prepend] at hu
      cases δ₀ <;> simp only [Val.lookup, Option.map_eq_some_iff] at hl hu <;> try contradiction
      · rcases hu with ⟨z₀', hup, rfl⟩; exact .pair (ih0b vh'' z₀' hl hup) ih1a
      · rcases hu with ⟨z₁', hup, rfl⟩; exact .pair ih0a (ih1b vh'' z₁' hl hup)
  | left τ' h ih =>
    obtain ⟨iha, ihb⟩ := ih hns
    refine ⟨.left τ' iha, fun vh' z' hl hu => ?_⟩
    rcases Hole.ValHole.cases_head vh' with rfl | ⟨δ₀, vh'', rfl⟩
    · cases hl; cases hu; rw [EvalValData.det (.left τ' h) hev_v]; exact hev_sym
    · rw [Val.lookup_prepend] at hl; rw [Val.update_prepend] at hu
      cases δ₀ <;> simp only [Val.lookup, Option.map_eq_some_iff] at hl hu <;> try contradiction
      rcases hu with ⟨z₀', hup, rfl⟩; exact .left τ' (ihb vh'' z₀' hl hup)
  | right τ' h ih =>
    obtain ⟨iha, ihb⟩ := ih hns
    refine ⟨.right τ' iha, fun vh' z' hl hu => ?_⟩
    rcases Hole.ValHole.cases_head vh' with rfl | ⟨δ₀, vh'', rfl⟩
    · cases hl; cases hu; rw [EvalValData.det (.right τ' h) hev_v]; exact hev_sym
    · rw [Val.lookup_prepend] at hl; rw [Val.update_prepend] at hu
      cases δ₀ <;> simp only [Val.lookup, Option.map_eq_some_iff] at hl hu <;> try contradiction
      rcases hu with ⟨z₀', hup, rfl⟩; exact .right τ' (ihb vh'' z₀' hl hup)
  | borrowMut ℓ' _ ih =>
    obtain ⟨iha, ihb⟩ := ih hns
    refine ⟨.borrowMut ℓ' iha, fun vh' z' hl hu => ?_⟩
    rcases Hole.ValHole.cases_head vh' with rfl | ⟨δ₀, vh'', rfl⟩
    · cases hl; simp [Val.isPlainVal] at hp
    · rw [Val.lookup_prepend] at hl; rw [Val.update_prepend] at hu
      cases δ₀ <;> simp only [Val.lookup, Option.map_eq_some_iff] at hl hu <;> try contradiction
      rcases hu with ⟨z₀', hup, rfl⟩; exact .borrowMut ℓ' (ihb vh'' z₀' hl hup)
  | loanShr ℓ' _ ih =>
    obtain ⟨iha, ihb⟩ := ih hns
    refine ⟨.loanShr ℓ' iha, fun vh' z' hl hu => ?_⟩
    rcases Hole.ValHole.cases_head vh' with rfl | ⟨δ₀, vh'', rfl⟩
    · cases hl; simp [Val.isPlainVal] at hp
    · rw [Val.lookup_prepend] at hl; rw [Val.update_prepend] at hu
      cases δ₀ <;> simp only [Val.lookup, Option.map_eq_some_iff] at hl hu <;> try contradiction
      rcases hu with ⟨z₀', hup, rfl⟩; exact .loanShr ℓ' (ihb vh'' z₀' hl hup)
  | @borrowShr ℓ' τ' w_s hv_w hfw _ ih =>
    obtain ⟨iha, ihb⟩ := ih (hno_sym_find ℓ' w_s hfw)
    have hev' : EvalValData Ω_r ρ' (.borrowShr ℓ' τ') hv_w := by
      rcases hstep ℓ' w_s hfw with hfw' | ⟨vh'', w_s', hl', hu', hfw'⟩
      · exact .borrowShr τ' hfw' iha
      · exact .borrowShr τ' hfw' (ihb vh'' w_s' hl' hu')
    refine ⟨hev', fun vh' _ hl _ => ?_⟩
    rcases Hole.ValHole.cases_head vh' with rfl | ⟨δ₀, _, rfl⟩
    · cases hl; simp [Val.isPlainVal] at hp
    · rw [Val.lookup_prepend] at hl; cases δ₀ <;> cases hl
  | @borrowRes ℓ' τ' w_s hv_w hfw _ ih =>
    obtain ⟨iha, ihb⟩ := ih (hno_sym_find ℓ' w_s hfw)
    have hev' : EvalValData Ω_r ρ' (.borrowRes ℓ' τ') hv_w := by
      rcases hstep ℓ' w_s hfw with hfw' | ⟨vh'', w_s', hl', hu', hfw'⟩
      · exact .borrowRes τ' hfw' iha
      · exact .borrowRes τ' hfw' (ihb vh'' w_s' hl' hu')
    refine ⟨hev', fun vh' _ hl _ => ?_⟩
    rcases Hole.ValHole.cases_head vh' with rfl | ⟨δ₀, _, rfl⟩
    · cases hl; simp [Val.isPlainVal] at hp
    · rw [Val.lookup_prepend] at hl; cases δ₀ <;> cases hl

private theorem agree_of_step_toSymbolic_lift {qTargets : FracMap} {Ω_l Ω_r : State}
    {ρ : DataEnv} {S : ShrCtx} {v : Val} {σ : SymId} {τ : Ty} {hv : DataVal}
    (hfresh : Ω_l.FreshSym σ) (hp : v.isPlainVal = Bool.true) (hev_v : EvalValData Ω_l ρ v (some hv))
    (hstep : ∀ ℓ' w_s, Ω_l.findSharedLoanVal? ℓ' = some w_s →
      Ω_r.findSharedLoanVal? ℓ' = some w_s ∨
        ∃ vh' w_s', w_s.lookup vh' = some v ∧ w_s.update vh' (.sym σ τ) = some w_s' ∧
          Ω_r.findSharedLoanVal? ℓ' = some w_s')
    (hagree : ShrCtxLocalEvalAgree qTargets Ω_l ρ S) :
    ShrCtxLocalEvalAgree qTargets Ω_r (ρ.set (.sym σ) hv) S := by
  let ρ' := ρ.set (.sym σ) hv
  have hρ_old : ∀ σ', σ' ≠ σ → ρ'.lookup? (.sym σ') = ρ.lookup? (.sym σ') := fun σ' hne => by
    simp [ρ', DataEnv.lookup?_set, hne]
  have hρ_new : ρ'.lookup? (.sym σ) = some hv := by simp [ρ', DataEnv.lookup?_set]
  have hno_sym_find : ∀ ℓ' w_s, Ω_l.findSharedLoanVal? ℓ' = some w_s → w_s.containsSym σ = Bool.false :=
    fun ℓ' w_s hfw => Bool.eq_false_iff.mpr fun hc =>
      not_freshSym_of_findSharedLoanVal? hfw hc hfresh
  intro ℓ u_pl hv_s hq hS
  obtain ⟨w_s, hfw, hew⟩ := hagree ℓ u_pl hv_s hq hS
  obtain ⟨heva, hevb⟩ := evalVal_congr_toSymbolic_lift hp hstep hρ_old hρ_new hev_v hno_sym_find
    (hno_sym_find ℓ w_s hfw) hew
  rcases hstep ℓ w_s hfw with hfw' | ⟨vh', w_s', hl', hu', hfw'⟩
  · exact ⟨w_s, hfw', heva⟩
  · exact ⟨w_s', hfw', hevb vh' w_s' hl' hu'⟩

section NestedSection2

variable {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
  {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]

private theorem bigSepL_OwnAbsEntryNested_frac_none_lift {γt : LLBC.ThreadId} {M : CoPset}
    {L : Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx} {ρ : SemEnv Eff}
    {ctx : NestedResCtx GF} {fracsReq fracsOut : AbsId → FracMap} {abs : List RegionAbs}
    {extraOutsFn extraInsFn : AbsId → List (AbsId × (List DataVal → IProp GF))}
    {extraShrOutsFn extraShrInsFn : AbsId → List (AbsId × IProp GF)}
    {ℓ : Loan} (hnone : ∀ B ∈ abs, B.containsBorrowShrRes ℓ = Bool.false) :
    OwnAbsListNested (GF := GF) γt M L S S_sym ρ ctx fracsReq fracsOut abs extraOutsFn extraInsFn
        extraShrOutsFn extraShrInsFn ⊢
      OwnAbsListNested γt M L S S_sym ρ ctx fracsReq fracsOut abs extraOutsFn extraInsFn
        extraShrOutsFn extraShrInsFn ∗
      ⌜∀ B ∈ abs, fracsOut B.absId ℓ = none⌝ := by
  dsimp only [OwnAbsListNested]
  refine (BI.BigSepL.bigSepL_mono fun {_ B} hB => (OwnAbsEntryNested.extract_dom.trans
    (BI.sep_mono_right (BI.pure_mono fun h => show fracsOut B.absId ℓ = none from by
      have h0 := h.2 ℓ
      rw [RegionAbs.containsTopBorrowShrRes_false_of_containsBorrowShrRes_false
        (hnone B (List.mem_of_getElem? hB))] at h0
      cases hf : fracsOut B.absId ℓ with
      | none => rfl
      | some _ => simp [hf] at h0)))).trans ?_
  refine BI.BigSepL.bigSepL_sep_eqv.1.trans (BI.sep_mono_right ?_)
  refine BI.BigSepL.bigSepL_pure_intro.trans (BI.pure_mono fun h B hB => ?_)
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hB
  exact h i abs[i] (List.getElem?_eq_getElem hi)

theorem stateRel_absEndSharedLoan_nested_sound {γt : LLBC.ThreadId} {M : CoPset}
    {bMap : Var → Option PL.BlockId} {qTargets : FracMap}
    {L_ext : Loan → Option LLBC.Loan} {S_ext : ShrCtx} {ctx : NestedResCtx GF}
    {Ω_l Ω_r : State} {ρ : SemEnv Eff} {h : Hole} {ℓ : Loan} {v : Val}
    (hwf : NestedReorgBaseWF Ω_l ρ) (hinAbs : h.insideAbs = Bool.true)
    (hlook : Ω_l.lookup h = some (.loanShr ℓ v))
    (hnoBor : ¬ Ω_l.containsBorrowShrRes ℓ) (hupd : Ω_l.update h v = some Ω_r)
    (hfreshLoan : Ω_r.FreshLoan ℓ) (huniq : h.UniqueAbsIn Ω_l)
    (hnoTopBsr : v.hasTopBorrowShrRes = Bool.false)
    (hnotTopStatic : h.insideStaticAbs Ω_l = Bool.true → h.insideSharedValue = Bool.true)
    {S_sym_ext : SymCtx} :
    OwnStateNestedBaseFrameAt (GF := GF) γt M bMap qTargets L_ext S_ext ctx Ω_l ρ S_sym_ext ⊢
      |={M}=> ⌜NestedReorgBaseWF Ω_r ρ⌝ ∗
        OwnStateNestedBaseFrameAt γt M bMap qTargets L_ext S_ext ctx Ω_r ρ S_sym_ext := by
  have hwf' := hwf.preserves_absEndSharedLoan hinAbs hlook hnoBor hupd hfreshLoan huniq hnoTopBsr hnotTopStatic
  obtain ⟨aid, idx, A, v_r, v_r', _, hfind, hidx, hlt, hvl, hvu, rfl⟩ :=
    abs_lookup_update_of_insideAbs_true hinAbs hlook hupd
  have haid : aid = A.absId := (beq_iff_eq.mp (List.find?_some (p := fun B : RegionAbs => B.absId == aid) hfind)).symm
  subst haid
  have hmemA := List.mem_of_find?_eq_some hfind
  let A' : RegionAbs := { A with vals := A.vals.set idx v_r' }
  have hnd_r : ((Ω_l.updateAbsVals A.absId (A.vals.set idx v_r')).abs.map RegionAbs.absId).Nodup :=
    hwf'.wf.allUniqueAbs
  have hmemA' : A' ∈ (Ω_l.updateAbsVals A.absId (A.vals.set idx v_r')).abs :=
    List.mem_map.mpr ⟨A, hmemA, by simp [A']⟩
  have hA_ls : A.containsLoanShr ℓ = Bool.true := by
    simp only [RegionAbs.containsLoanShr, List.any_eq_true]
    exact ⟨v_r, List.mem_of_getElem? hidx, val_containsLoanShr_of_lookup_lift hvl (by simp [Val.containsLoanShr])⟩
  have hstep : ∀ ℓ' w_s, ℓ' ≠ ℓ → Ω_l.findSharedLoanVal? ℓ' = some w_s →
      (Ω_l.updateAbsVals A.absId (A.vals.set idx v_r')).findSharedLoanVal? ℓ' = some w_s ∨
        ∃ vh' w_s', w_s.lookup vh' = some (.loanShr ℓ v) ∧ w_s.update vh' v = some w_s' ∧
          (Ω_l.updateAbsVals A.absId (A.vals.set idx v_r')).findSharedLoanVal? ℓ' = some w_s' := by
    intro ℓ' w_s hne hfw
    rw [State.findSharedLoanVal?_eq_some_iff (hwf.uniqueLoanShr ℓ')] at hfw
    rcases hfw with ⟨id₀, z₀, hg₀, hfz⟩ | ⟨A₀, hA₀, z₀, hz₀, hfz⟩
    · exact .inl ((State.findSharedLoanVal?_eq_some_iff (hwf'.uniqueLoanShr ℓ')).mpr (.inl ⟨id₀, z₀, hg₀, hfz⟩))
    · by_cases hBid : A₀.absId = A.absId
      · have hBA : A₀ = A := abs_eq_of_nodup_absId hwf.wf.allUniqueAbs hA₀ hmemA hBid
        subst A₀
        obtain ⟨j, hj_lt, rfl⟩ := List.mem_iff_getElem.mp hz₀
        by_cases hji : j = idx
        · subst hji
          have hv_eq : A.vals[j] = v_r := by simpa [List.getElem?_eq_getElem hj_lt] using hidx
          rw [hv_eq] at hfz
          have hmem_v' : v_r' ∈ A'.vals := List.mem_of_getElem? (i := j) (by simp [A', hj_lt])
          rcases val_findSharedLoan?_of_endLoanShr_lift hne hvl hvu hfz with
            heq | ⟨vh', w_s', hl'', hu'', hf''⟩
          · exact .inl ((State.findSharedLoanVal?_eq_some_iff (hwf'.uniqueLoanShr ℓ')).mpr (.inr ⟨A', hmemA', v_r', hmem_v', heq⟩))
          · exact .inr ⟨vh', w_s', hl'', hu'', (State.findSharedLoanVal?_eq_some_iff (hwf'.uniqueLoanShr ℓ')).mpr
              (.inr ⟨A', hmemA', v_r', hmem_v', hf''⟩)⟩
        · have hmem_z : A.vals[j] ∈ A'.vals := List.mem_of_getElem? (i := j)
            (by simp [A', List.getElem?_set_ne (Ne.symm hji), List.getElem?_eq_getElem hj_lt])
          exact .inl ((State.findSharedLoanVal?_eq_some_iff (hwf'.uniqueLoanShr ℓ')).mpr (.inr ⟨A', hmemA', A.vals[j], hmem_z, hfz⟩))
      · have hmemA₀ : A₀ ∈ (Ω_l.updateAbsVals A.absId (A.vals.set idx v_r')).abs :=
          List.mem_map.mpr ⟨A₀, hA₀, by simp [hBid]⟩
        exact .inl ((State.findSharedLoanVal?_eq_some_iff (hwf'.uniqueLoanShr ℓ')).mpr (.inr ⟨A₀, hmemA₀, z₀, hz₀, hfz⟩))
  have hrev : ∀ ℓ' w_s', (Ω_l.updateAbsVals A.absId (A.vals.set idx v_r')).findSharedLoanVal? ℓ' = some w_s' →
      ∃ w_s, Ω_l.findSharedLoanVal? ℓ' = some w_s ∧
        (w_s' = w_s ∨ ∃ vh', w_s.lookup vh' = some (.loanShr ℓ v) ∧ w_s.update vh' v = some w_s') := by
    intro ℓ' w_s' hfw'
    have hne : ℓ' ≠ ℓ := fun he => by
      subst he
      have hcl' : (Ω_l.updateAbsVals A.absId (A.vals.set idx v_r')).containsLoanShr ℓ' := by
        rcases (State.findSharedLoanVal?_eq_some_iff (hwf'.uniqueLoanShr ℓ')).mp hfw' with
          ⟨id₀, z₀, hg₀, hfz⟩ | ⟨B, hB, z₀, hz₀, hfz⟩
        · exact .inl ⟨id₀, z₀, hg₀, by
            cases hc : z₀.containsLoanShr ℓ' with
            | false => rw [findSharedLoan?_eq_none_of_contains_false_lift hc] at hfz; cases hfz
            | true => rfl⟩
        · exact .inr ⟨B, hB, List.any_eq_true.mpr ⟨z₀, hz₀, by
            cases hc : z₀.containsLoanShr ℓ' with
            | false => rw [findSharedLoan?_eq_none_of_contains_false_lift hc] at hfz; cases hfz
            | true => rfl⟩⟩
      exact hfreshLoan (State.containsLoan_of_containsLoanShr hcl')
    obtain ⟨w_s, hfw⟩ := State.exists_findSharedLoanVal?_of_containsLoanShr (hwf.uniqueLoanShr ℓ') (by
      rcases (State.findSharedLoanVal?_eq_some_iff (hwf'.uniqueLoanShr ℓ')).mp hfw' with
        ⟨id₀, z₀, hg₀, hfz⟩ | ⟨B, hB, z₀, hz₀, hfz⟩
      · exact .inl ⟨id₀, z₀, hg₀, by
          cases hc : z₀.containsLoanShr ℓ' with
          | false => rw [findSharedLoan?_eq_none_of_contains_false_lift hc] at hfz; cases hfz
          | true => rfl⟩
      · rcases List.mem_map.mp hB with ⟨B₀, hB₀, rfl⟩
        by_cases hBid : B₀.absId = A.absId
        · have hBA := abs_eq_of_nodup_absId hwf.wf.allUniqueAbs hB₀ hmemA hBid
          subst B₀; simp only [beq_self_eq_true, ↓reduceIte] at hz₀
          rcases List.mem_or_eq_of_mem_set hz₀ with hmem_z | hzeq
          · exact .inr ⟨A, hmemA, List.any_eq_true.mpr ⟨z₀, hmem_z, by
              cases hc : z₀.containsLoanShr ℓ' with
              | false => rw [findSharedLoan?_eq_none_of_contains_false_lift hc] at hfz; cases hfz
              | true => rfl⟩⟩
          · have hcv' : Val.containsLoanShr ℓ' z₀ = Bool.true := by
              cases hc : Val.containsLoanShr ℓ' z₀ with
              | false => rw [findSharedLoan?_eq_none_of_contains_false_lift hc] at hfz; cases hfz
              | true => rfl
            rw [hzeq] at hcv'
            have hcv : Val.containsLoanShr ℓ' v_r = Bool.true := by
              rcases containsLoanShr_of_val_update hvu hcv' with h0 | h1
              · exact h0
              · exact val_containsLoanShr_of_lookup_lift hvl (by simp [Val.containsLoanShr, h1])
            exact .inr ⟨A, hmemA, List.any_eq_true.mpr ⟨v_r, List.mem_of_getElem? hidx, hcv⟩⟩
        · simp only [beq_false_of_ne hBid, Bool.false_eq_true, ↓reduceIte] at hz₀
          exact .inr ⟨B₀, hB₀, List.any_eq_true.mpr ⟨z₀, hz₀, by
            cases hc : z₀.containsLoanShr ℓ' with
            | false => rw [findSharedLoan?_eq_none_of_contains_false_lift hc] at hfz; cases hfz
            | true => rfl⟩⟩)
    refine ⟨w_s, hfw, ?_⟩
    rcases hstep ℓ' w_s hne hfw with heq | ⟨vh', w_s'', hl'', hu'', heq⟩
    · rw [heq] at hfw'; cases hfw'; exact .inl rfl
    · rw [heq] at hfw'; cases hfw'; exact .inr ⟨vh', hl'', hu''⟩
  have hmut_slot : activeLoanMutTys v_r' = activeLoanMutTys v_r :=
    val_activeLoanMutTys_of_update_lift hvl hvu rfl
  have hbor_slot : activeBorrowMutTys v_r' = activeBorrowMutTys v_r :=
    val_activeBorrowMutTys_of_update_same_ty_lift hvl hvu rfl rfl
  have hmutA : regionAbsLoanMutTys A' = regionAbsLoanMutTys A := list_set_flatMap_eq _ hidx hmut_slot
  have hborA : regionAbsBorrowMutTys A' = regionAbsBorrowMutTys A := list_set_flatMap_eq _ hidx hbor_slot
  have hbrA : ∀ ℓ', A'.containsBorrowShrRes ℓ' = A.containsBorrowShrRes ℓ' := fun ℓ' =>
    list_set_any_eq _ hidx (val_containsBorrowShrRes_of_update hvl hvu rfl)
  have hbrTopA : ∀ ℓ', A'.containsTopBorrowShrRes ℓ' = A.containsTopBorrowShrRes ℓ' := fun ℓ' =>
    list_set_any_eq _ hidx (val_containsTopBorrowShrRes_of_update_lift hvl hvu
      (by simp [Val.containsTopBorrowShrRes,
        Val.containsTopBorrowShrRes_eq_false_of_hasTopBorrowShrRes_false hnoTopBsr]))
  have hlsA : ∀ ℓ', ℓ' ≠ ℓ → A.containsLoanShr ℓ' = Bool.true → A'.containsLoanShr ℓ' = Bool.true := by
    intro ℓ' hne hc
    simp only [RegionAbs.containsLoanShr, List.any_eq_true] at hc ⊢
    rcases hc with ⟨z, hz, hcz⟩
    obtain ⟨j, hj_lt, rfl⟩ := List.mem_iff_getElem.mp hz
    by_cases hji : j = idx
    · subst hji
      have hv_eq : A.vals[j] = v_r := by simpa [List.getElem?_eq_getElem hj_lt] using hidx
      rw [hv_eq] at hcz
      exact ⟨v_r', List.mem_of_getElem? (i := j) (by simp [A', hj_lt]),
        val_containsLoanShr_of_update_loanShr_ne_lift hne hvl hvu hcz⟩
    · exact ⟨A.vals[j], List.mem_of_getElem? (i := j)
        (by simp [A', List.getElem?_set_ne (Ne.symm hji), List.getElem?_eq_getElem hj_lt]), hcz⟩
  have hlsA_rev : ∀ ℓ', A'.containsLoanShr ℓ' = Bool.true → A.containsLoanShr ℓ' = Bool.true := by
    intro ℓ' hc
    simp only [RegionAbs.containsLoanShr, List.any_eq_true] at hc ⊢
    rcases hc with ⟨z, hz, hcz⟩
    rcases List.mem_or_eq_of_mem_set hz with hmem | rfl
    · exact ⟨z, hmem, hcz⟩
    · rcases containsLoanShr_of_val_update hvu hcz with h0 | h1
      · exact ⟨v_r, List.mem_of_getElem? hidx, h0⟩
      · exact ⟨v_r, List.mem_of_getElem? hidx, val_containsLoanShr_of_lookup_lift hvl (by simp [Val.containsLoanShr, h1])⟩
  have hsb_perm_slot : (valAllSymBs v_r').Perm (valAllSymBs v_r) :=
    valAllSymBs_perm_of_update_lift hvl hvu (.refl _)
  have hsb_perm : (stateValSymBs (Ω_l.updateAbsVals A.absId (A.vals.set idx v_r'))).Perm (stateValSymBs Ω_l) :=
    stateValSymBs_updateAbsVals_perm_lift hwf.wf.allUniqueAbs hfind hidx hsb_perm_slot
  iintro Hframe
  icases OwnStateNestedBaseFrameAt.destr $$ Hframe with
    ⟨%L, %S, %S_sym, %uMap, %fracsEnv, %loanFracsEnv, %fracsReq, %fracsOut,
      %f_pool, %ls_pool, %edges, %hExt, ⟨%hp, %hedges⟩, Henv, Habs, Hpool, Hsb⟩
  rcases hp with ⟨hnd, hsb_nd, hsb_some, hproj_some, hls_nd, hcov, hpool_res, hshr_e, hshr_a,
    hqt, hS, hval, hagree, hL_ext, hS_ext, hdag⟩
  icases bigSepM_OwnIdEntry_frac_none (fun id' z' hg' =>
    Bool.eq_false_iff.mpr fun hc => hnoBor (.inl ⟨id', z', hg', hc⟩)) $$ Henv with ⟨Henv, %he_ℓ⟩
  icases bigSepL_OwnAbsEntryNested_frac_none_lift (fun B hB =>
    Bool.eq_false_iff.mpr fun hc => hnoBor (.inr ⟨B, hB, hc⟩)) $$ Habs with ⟨Habs, %ho_none⟩
  have ho_ℓ : foldAbsFrac Ω_l.abs fracsOut ℓ = none := foldAbsFrac_eq_none_of_forall ho_none
  icases (OwnAbsListNested.focus_abs hnd hmemA).mp $$ Habs with ⟨HA, Hrest⟩
  icases shrTokBag_extract_opt γt L S ℓ hls_nd hcov $$ Hpool with ⟨Htok, Hpool'⟩
  have hle_req : optQpLe (fracsReq A.absId ℓ) (f_pool ℓ) := by
    have h1 := hshr_a ℓ A hmemA hA_ls
    dsimp only [FracMap.add] at h1; rw [he_ℓ, ho_ℓ] at h1
    simpa [optQpAdd_none_right] using h1
  ihave Htok_req := optShrTok_of_optQpLe γt L S ℓ hle_req $$ Htok
  ihave HA' := OwnAbsEntryNested.deposit_req_to_rawHeld (A := A) (A' := A') ℓ rfl hmutA hborA hbrTopA
    hlsA rfl rfl (NestedShrTriple.set_of_le hidx (ShrSkelLe.of_update hvl hvu (ShrSkelLe.endLoanShr ℓ v)))
    rfl rfl (fun hs _ => hwf'.staticRegionsWF.staticWF_of_isStatic hmemA' hs) $$ Htok_req HA
  let fracsReq' : AbsId → FracMap := fun aid' =>
    if aid' == A.absId then (fun ℓ' => if ℓ' == ℓ then none else fracsReq aid' ℓ') else fracsReq aid'
  have hreq_A' : fracsReq' A.absId = fun ℓ' => if ℓ' == ℓ then none else fracsReq A.absId ℓ' := by
    simp [fracsReq']
  ihave HA'' : OwnAbsEntryNested (GF := GF) γt M L S S_sym ρ ctx (fracsReq' A.absId) (fracsOut A.absId)
      { A with vals := A.vals.set idx v_r' } (edgesExtraOuts edges A.absId) (edgesExtraIns edges A.absId)
      (edgesExtraShrOuts edges A.absId) (edgesExtraShrIns edges A.absId) $$ [HA']
  · rw [hreq_A']; iexact HA'
  ihave Hrest' : OwnAbsListNested (GF := GF) γt M L S S_sym ρ ctx fracsReq' fracsOut
      (Ω_l.abs.filter fun B => B.absId != A.absId) (edgesExtraOuts edges) (edgesExtraIns edges)
      (edgesExtraShrOuts edges) (edgesExtraShrIns edges) $$ [Hrest]
  · iapply (OwnAbsListNested.congr_fracs (fun C hC => by
      have hne : C.absId ≠ A.absId := bne_iff_ne.mp (List.mem_filter.mp hC).2
      simp [fracsReq', hne]) (fun _ _ => rfl)) $$ Hrest
  ihave Habs' := (OwnAbsListNested.updateAbsVals (vals' := A.vals.set idx v_r') hnd hmemA).mpr $$ [HA'' Hrest']
  · iframe HA'' Hrest'
  let S' : ShrCtx := S.put ℓ none
  let f_pool' : FracMap := fun ℓ' => if ℓ' == ℓ then none else f_pool ℓ'
  have hS_put : ∀ ℓ', ℓ' ≠ ℓ → S' ℓ' = S ℓ' := fun ℓ' hne => ShrCtx.put_ne S none hne
  have hno_cl_env : ∀ id' w' ℓ', Ω_l id' = some w' → w'.containsLoan ℓ' = Bool.true → S' ℓ' = S ℓ' :=
    fun id' w' ℓ' hg hc => hS_put ℓ' fun he => by subst he; exact hfreshLoan (.inl ⟨id', w', hg, hc⟩)
  have hno_cl_abs : ∀ B ∈ (Ω_l.updateAbsVals A.absId (A.vals.set idx v_r')).abs,
      ∀ ℓ', B.containsLoan ℓ' = Bool.true → S' ℓ' = S ℓ' :=
    fun B hB ℓ' hc => hS_put ℓ' fun he => by subst he; exact hfreshLoan (.inr ⟨B, hB, hc⟩)
  have hft_ℓ : FracMap.add f_pool' (FracMap.add (foldEnvFrac (Ω_l.updateAbsVals A.absId (A.vals.set idx v_r')).env fracsEnv)
      (foldAbsFrac (Ω_l.updateAbsVals A.absId (A.vals.set idx v_r')).abs fracsOut)) ℓ = none := by
    have hfp : f_pool' ℓ = none := by simp [f_pool']
    have ho' : foldAbsFrac (Ω_l.updateAbsVals A.absId (A.vals.set idx v_r')).abs fracsOut ℓ = none := by
      dsimp only [State.updateAbsVals]; rw [foldAbsFrac_updateAbsVals]; exact ho_ℓ
    have he' : foldEnvFrac (Ω_l.updateAbsVals A.absId (A.vals.set idx v_r')).env fracsEnv ℓ = none := he_ℓ
    dsimp only [FracMap.add]; rw [hfp, he', ho']; rfl
  have hft_ne : ∀ ℓ', ℓ' ≠ ℓ →
      FracMap.add f_pool' (FracMap.add (foldEnvFrac (Ω_l.updateAbsVals A.absId (A.vals.set idx v_r')).env fracsEnv)
        (foldAbsFrac (Ω_l.updateAbsVals A.absId (A.vals.set idx v_r')).abs fracsOut)) ℓ' =
      FracMap.add f_pool (FracMap.add (foldEnvFrac Ω_l.env fracsEnv) (foldAbsFrac Ω_l.abs fracsOut)) ℓ' := by
    intro ℓ' hne
    have hfp : f_pool' ℓ' = f_pool ℓ' := by simp [f_pool', hne]
    dsimp only [FracMap.add, State.updateAbsVals]
    rw [hfp, foldAbsFrac_updateAbsVals]
  have hglob_no_br : ∀ ℓ' w_s, Ω_l.findSharedLoanVal? ℓ' = some w_s → w_s.containsBorrowShrRes ℓ = Bool.false :=
    fun ℓ' w_s hf => Bool.eq_false_iff.mpr fun hc => hnoBor (containsBorrowShrRes_of_findSharedLoanVal? hf hc)
  have hedges' : HandoffEdgesWF (Ω_l.updateAbsVals A.absId (A.vals.set idx v_r')) edges := fun e he => by
    obtain ⟨⟨P, hP, hPid⟩, ⟨C, hC, hCid, hCw⟩⟩ := hedges e he
    refine ⟨⟨_, List.mem_map_of_mem hP, ?_⟩, ⟨_, List.mem_map_of_mem hC, ?_, ?_⟩⟩
    · split <;> simp [hPid]
    · split <;> simp [hCid]
    · split <;> exact hCw
  have hExt' : ExtSymCtxPin S_sym_ext S_sym (Ω_l.updateAbsVals A.absId (A.vals.set idx v_r')) :=
    extSymCtxPin_of_update_lift hExt hupd (fun σ _ hnv =>
      Bool.eq_false_iff.mpr fun hvc => hnv (EnvStateITree.containsValsSym_of_lookup hlook (by simp [Val.containsSym, hvc])))
  imodintro
  isplitl []; · ipureintro; exact hwf'
  unfold OwnStateNestedBaseFrameAt OwnStateNested
  iexists L, S', S_sym, uMap, fracsEnv, loanFracsEnv, fracsReq', fracsOut, f_pool', ls_pool
  isplitl []; · ipureintro; exact hExt'
  iexists edges
  isplitl []
  · ipureintro
    refine ⟨⟨hnd_r, hsb_perm.nodup_iff.mpr hsb_nd, fun σ hm => hsb_some σ (hsb_perm.subset hm),
      fun B hB p hp hnp => ?_, hls_nd, fun ℓ' hs => ?_, fun ℓ' hc' => ?_, fun ℓ' hex => ?_,
      fun ℓ' B hB hc' => ?_, fun ℓ' q' hq => ?_, fun ℓ' hs => ?_, fun ℓ' w_s' hfw' => ?_,
      fun ℓ' u_pl hv_s hq hS' => ?_, fun ℓ' ℓ_pl hLe => ?_, fun ℓ' us hSe => ?_,
      updateAbsVals_dag_lift (aid := A.absId) (vals' := A.vals.set idx v_r') hdag⟩, hedges'⟩
    · rcases List.mem_map.mp hB with ⟨B₀, hB₀, rfl⟩
      split at hp <;> exact hproj_some B₀ hB₀ p hp hnp
    · by_cases he : ℓ' = ℓ
      · subst he; simp [f_pool'] at hs
      · exact hcov ℓ' (by simpa [f_pool', he] using hs)
    · have hne : ℓ' ≠ ℓ := fun he => hfreshLoan (he ▸ State.containsLoan_of_containsLoanShr hc')
      have hc : Ω_l.containsLoanShr ℓ' := by
        rcases hc' with ⟨id₀, z₀, hg₀, hcz⟩ | ⟨B, hB, hcz⟩
        · exact .inl ⟨id₀, z₀, hg₀, hcz⟩
        · rcases List.mem_map.mp hB with ⟨B₀, hB₀, rfl⟩
          by_cases hBid : B₀.absId = A.absId
          · have hBA := abs_eq_of_nodup_absId hwf.wf.allUniqueAbs hB₀ hmemA hBid
            subst B₀; simp only [beq_self_eq_true, ↓reduceIte] at hcz
            exact .inr ⟨A, hmemA, hlsA_rev ℓ' hcz⟩
          · simp only [beq_false_of_ne hBid, Bool.false_eq_true, ↓reduceIte] at hcz
            exact .inr ⟨B₀, hB₀, hcz⟩
      simpa [f_pool', hne] using hpool_res ℓ' hc
    · have hne : ℓ' ≠ ℓ := fun he => hfreshLoan (he ▸ State.containsLoan_of_containsLoanShr (.inl hex))
      rw [hft_ne ℓ' hne]; exact hshr_e ℓ' hex
    · have hne : ℓ' ≠ ℓ := fun he => hfreshLoan (he ▸ State.containsLoan_of_containsLoanShr (.inr ⟨B, hB, hc'⟩))
      rw [hft_ne ℓ' hne]
      rcases List.mem_map.mp hB with ⟨B₀, hB₀, rfl⟩
      by_cases hBid : B₀.absId = A.absId
      · have hBA := abs_eq_of_nodup_absId hwf.wf.allUniqueAbs hB₀ hmemA hBid
        subst B₀
        have hreq_eq : fracsReq' A.absId ℓ' = fracsReq A.absId ℓ' := by simp [fracsReq', hne]
        simpa [hreq_eq] using hshr_a ℓ' A hmemA (hlsA_rev ℓ' (by simpa using hc'))
      · simp only [beq_false_of_ne hBid, Bool.false_eq_true, ↓reduceIte] at hc' ⊢
        simpa [fracsReq', hBid] using hshr_a ℓ' B₀ hB₀ hc'
    · obtain ⟨hbr₀, hns₀, hft₀⟩ := hqt ℓ' q' hq
      have hne : ℓ' ≠ ℓ := fun he => hnoBor (he ▸ hbr₀)
      have hbr' : (Ω_l.updateAbsVals A.absId (A.vals.set idx v_r')).containsBorrowShrRes ℓ' := by
        rcases hbr₀ with ⟨id₀, z₀, hg₀, hcz⟩ | ⟨B₀, hB₀, hcz⟩
        · exact .inl ⟨id₀, z₀, hg₀, hcz⟩
        · by_cases hBid : B₀.absId = A.absId
          · have hBA := abs_eq_of_nodup_absId hwf.wf.allUniqueAbs hB₀ hmemA hBid
            subst B₀; exact .inr ⟨A', hmemA', (hbrA ℓ').trans hcz⟩
          · exact .inr ⟨B₀, List.mem_map.mpr ⟨B₀, hB₀, by simp [hBid]⟩, hcz⟩
      have hns' : ¬ (Ω_l.updateAbsVals A.absId (A.vals.set idx v_r')).containsLoanShr ℓ' := fun hc' => by
        rcases hc' with ⟨id₀, z₀, hg₀, hcz⟩ | ⟨B, hB, hcz⟩
        · exact hns₀ (.inl ⟨id₀, z₀, hg₀, hcz⟩)
        · rcases List.mem_map.mp hB with ⟨B₀, hB₀, rfl⟩
          by_cases hBid : B₀.absId = A.absId
          · have hBA := abs_eq_of_nodup_absId hwf.wf.allUniqueAbs hB₀ hmemA hBid
            subst B₀; exact hns₀ (.inr ⟨A, hmemA, hlsA_rev ℓ' (by simpa using hcz)⟩)
          · simp only [beq_false_of_ne hBid, Bool.false_eq_true, ↓reduceIte] at hcz
            exact hns₀ (.inr ⟨B₀, hB₀, hcz⟩)
      exact ⟨hbr', hns', by rw [hft_ne ℓ' hne]; exact hft₀⟩
    · have hne : ℓ' ≠ ℓ := fun he => by subst he; rw [hft_ℓ] at hs; simp at hs
      rw [hft_ne ℓ' hne] at hs; simpa [S', ShrCtx.put_ne S none hne] using hS ℓ' hs
    · have hne : ℓ' ≠ ℓ := fun he => hfreshLoan (he ▸ State.containsLoan_of_containsLoanShr (by
        rcases (State.findSharedLoanVal?_eq_some_iff (hwf'.uniqueLoanShr ℓ')).mp hfw' with
          ⟨id₀, z₀, hg₀, hfz⟩ | ⟨B, hB, z₀, hz₀, hfz⟩
        · exact .inl ⟨id₀, z₀, hg₀, by
            cases hc : z₀.containsLoanShr ℓ' with
            | false => rw [findSharedLoan?_eq_none_of_contains_false_lift hc] at hfz; cases hfz
            | true => rfl⟩
        · exact .inr ⟨B, hB, List.any_eq_true.mpr ⟨z₀, hz₀, by
            cases hc : z₀.containsLoanShr ℓ' with
            | false => rw [findSharedLoan?_eq_none_of_contains_false_lift hc] at hfz; cases hfz
            | true => rfl⟩⟩))
      obtain ⟨w_s, hfw, hcases⟩ := hrev ℓ' w_s' hfw'
      obtain ⟨u_pl, hv_s, hSℓ', hns, hvm⟩ := hval ℓ' w_s hfw
      have hfr_ws' : w_s'.containsLoanShr ℓ = Bool.false :=
        Bool.eq_false_iff.mpr fun hc => hfreshLoan (State.containsLoan_of_containsLoanShr (by
          rcases (State.findSharedLoanVal?_eq_some_iff (hwf'.uniqueLoanShr ℓ')).mp hfw' with
            ⟨id₀, z₀, hg₀, hfz⟩ | ⟨B, hB, z₀, hz₀, hfz⟩
          · exact .inl ⟨id₀, z₀, hg₀, val_containsLoanShr_sub_of_findSharedLoan?_lift hfz hc⟩
          · exact .inr ⟨B, hB, List.any_eq_true.mpr ⟨z₀, hz₀, val_containsLoanShr_sub_of_findSharedLoan?_lift hfz hc⟩⟩))
      refine ⟨u_pl, hv_s, by rw [hS_put ℓ' hne]; exact hSℓ', hns, ?_⟩
      rcases hcases with hweq | ⟨vh', hl', hu'⟩
      · rw [hweq]
        exact valMatchesLLBCShr_put_none_lift hvm (by rw [← hweq]; exact hfr_ws') (hglob_no_br ℓ' w_s hfw)
      · exact valMatchesLLBCShr_of_update_endLoanShr_lift hvm (hglob_no_br ℓ' w_s hfw) hl' hu' hfr_ws'
    · have hne : ℓ' ≠ ℓ := fun he => by subst he; simp [S'] at hS'
      rw [hS_put ℓ' hne] at hS'
      obtain ⟨w_s, hfw, hev⟩ := hagree ℓ' u_pl hv_s hq hS'
      have hev_step := evalVal_of_update_endLoanShr_lift (ℓ := ℓ) (v := v) hstep hglob_no_br
        hev (hglob_no_br ℓ' w_s hfw)
      rcases hstep ℓ' w_s hne hfw with hfw' | ⟨vh', w_s', hl', hu', hfw'⟩
      · exact ⟨w_s, hfw', hev_step.1⟩
      · exact ⟨w_s', hfw', hev_step.2 vh' w_s' hl' hu'⟩
    · obtain ⟨hcl₀, hnls₀, hnms₀, hL₀⟩ := hL_ext ℓ' ℓ_pl hLe
      have hne : ℓ' ≠ ℓ := fun he => hnls₀ (he ▸ .inr ⟨A, hmemA, hA_ls⟩)
      refine ⟨?_, fun hc' => ?_, fun hc' => ?_, hL₀⟩
      · rcases hcl₀ with ⟨id₀, z₀, hg₀, hcz⟩ | ⟨B₀, hB₀, hcz⟩
        · exact .inl ⟨id₀, z₀, hg₀, hcz⟩
        · by_cases hBid : B₀.absId = A.absId
          · have hBA := abs_eq_of_nodup_absId hwf.wf.allUniqueAbs hB₀ hmemA hBid
            subst B₀
            simp only [RegionAbs.containsLoan, RegionAbs.containsValsLoan, Bool.or_eq_true] at hcz
            rcases hcz with hv_c | hkp_c
            · rw [List.any_eq_true] at hv_c
              obtain ⟨z, hz, hcz⟩ := hv_c
              obtain ⟨j, hj_lt, hj_eq⟩ := List.mem_iff_getElem.mp hz
              by_cases hji : j = idx
              · subst hji
                have hv_eq : z = v_r := by rw [← hj_eq]; simpa [List.getElem?_eq_getElem hj_lt] using hidx
                subst hv_eq
                have hcv' : v_r'.containsLoan ℓ' = Bool.true :=
                  (val_containsLoan_of_update_lift hvl hvu (by simp [Val.containsLoan, hne])).trans hcz
                exact .inr ⟨A', hmemA', by
                  simp only [RegionAbs.containsLoan, RegionAbs.containsValsLoan, Bool.or_eq_true, List.any_eq_true]
                  exact .inl ⟨v_r', List.mem_of_getElem? (i := j) (by simp [A', hj_lt]), hcv'⟩⟩
              · have hz' : z ∈ A'.vals := List.mem_of_getElem? (i := j)
                  (by simp [A', List.getElem?_set_ne (Ne.symm hji), List.getElem?_eq_getElem hj_lt, hj_eq])
                exact .inr ⟨A', hmemA', by
                  simp only [RegionAbs.containsLoan, RegionAbs.containsValsLoan, Bool.or_eq_true, List.any_eq_true]
                  exact .inl ⟨z, hz', hcz⟩⟩
            · refine .inr ⟨A', hmemA', ?_⟩
              simp only [RegionAbs.containsLoan, Bool.or_eq_true]; exact .inr hkp_c
          · exact .inr ⟨B₀, List.mem_map.mpr ⟨B₀, hB₀, by simp [hBid]⟩, hcz⟩
      · exact hnls₀ (by
          rcases hc' with ⟨id₀, z₀, hg₀, hcz⟩ | ⟨B, hB, hcz⟩
          · exact .inl ⟨id₀, z₀, hg₀, hcz⟩
          · rcases List.mem_map.mp hB with ⟨B₀, hB₀, rfl⟩
            by_cases hBid : B₀.absId = A.absId
            · have hBA := abs_eq_of_nodup_absId hwf.wf.allUniqueAbs hB₀ hmemA hBid
              subst B₀; exact .inr ⟨A, hmemA, hlsA_rev ℓ' (by simpa using hcz)⟩
            · simp only [beq_false_of_ne hBid, Bool.false_eq_true, ↓reduceIte] at hcz
              exact .inr ⟨B₀, hB₀, hcz⟩)
      · exact hnms₀ (by
          rcases hc' with ⟨id₀, z₀, hg₀, hcz⟩ | ⟨B, hB, hcz⟩
          · exact .inl ⟨id₀, z₀, hg₀, hcz⟩
          · rcases List.mem_map.mp hB with ⟨B₀, hB₀, rfl⟩
            by_cases hBid : B₀.absId = A.absId
            · have hBA := abs_eq_of_nodup_absId hwf.wf.allUniqueAbs hB₀ hmemA hBid
              subst B₀
              simp only [RegionAbs.containsLoanMut, List.any_eq_true] at hcz ⊢
              rcases hcz with ⟨z, hz, hcz⟩
              simp only [beq_self_eq_true, ↓reduceIte] at hz
              rcases List.mem_or_eq_of_mem_set hz with hmem | hzeq
              · exact .inr ⟨A, hmemA, List.any_eq_true.mpr ⟨z, hmem, hcz⟩⟩
              · rw [hzeq] at hcz
                exact .inr ⟨A, hmemA, List.any_eq_true.mpr ⟨v_r, List.mem_of_getElem? hidx,
                  (val_containsLoanMut_of_update_lift hvl hvu rfl).symm.trans hcz⟩⟩
            · simp only [beq_false_of_ne hBid, Bool.false_eq_true, ↓reduceIte] at hcz
              exact .inr ⟨B₀, hB₀, hcz⟩)
    · obtain ⟨hq_some, hS_eq⟩ := hS_ext ℓ' us hSe
      obtain ⟨q', hq'⟩ := Option.isSome_iff_exists.mp hq_some
      have hne : ℓ' ≠ ℓ := fun he => hnoBor (he ▸ (hqt ℓ' q' hq').1)
      exact ⟨hq_some, by rw [hS_put ℓ' hne]; exact hS_eq⟩
  · isplitl [Henv]
    · dsimp only [State.updateAbsVals]
      iapply (BI.BigSepM.bigSepM_mono fun {id' w'} hg =>
        OwnIdEntry.congr_shrCtx fun ℓ' hc => hno_cl_env id' w' ℓ' hg hc) $$ Henv
    isplitl [Habs']
    · dsimp only [State.updateAbsVals] at hno_cl_abs ⊢
      iapply (OwnAbsListNested.congr_shrCtx hno_cl_abs) $$ Habs'
    isplitl [Hpool']
    · iapply (shrTokBag_congr_shrCtx fun ℓ' _ hs =>
        (hS_put ℓ' fun he => by subst he; simp at hs).symm) $$ Hpool'
    · iapply (symRawShrBagOf_perm hsb_perm).mpr; iexact Hsb

private theorem val_isShrDropVal_lift_props {v : Val} (h : v.isShrDropVal = Bool.true) :
    activeLoanMutTys v = [] ∧ activeBorrowMutTys v = [] ∧
      valAllSymBs v = [] ∧ (∀ ℓ', v.containsLoanShr ℓ' = Bool.false) ∧
      (∀ ℓ', v.containsLoanMut ℓ' = Bool.false) := by
  induction v with
  | lit _ | rawPtr _ _ _ | bot _ | sym _ _ | ignored _ | borrowShr _ _ =>
    exact ⟨rfl, rfl, rfl, fun _ => rfl, fun _ => rfl⟩
  | pair v₀ v₁ ih₀ ih₁ =>
    simp only [Val.isShrDropVal, Bool.and_eq_true] at h
    obtain ⟨hlm₀, hbm₀, hsb₀, hls₀, hmt₀⟩ := ih₀ h.1
    obtain ⟨hlm₁, hbm₁, hsb₁, hls₁, hmt₁⟩ := ih₁ h.2
    exact ⟨by simp [activeLoanMutTys, hlm₀, hlm₁],
      by simp [activeBorrowMutTys, hbm₀, hbm₁],
      by simp [valAllSymBs, hsb₀, hsb₁],
      fun ℓ' => by simp [Val.containsLoanShr, hls₀ ℓ', hls₁ ℓ'],
      fun ℓ' => by simp [Val.containsLoanMut, hmt₀ ℓ', hmt₁ ℓ']⟩
  | left _ _ ih | right _ _ ih =>
    obtain ⟨hlm, hbm, hsb, hls, hmt⟩ := ih h
    exact ⟨hlm, hbm, hsb, hls, hmt⟩
  | loanShr _ _ | loanMut _ _ | borrowMut _ _ | borrowRes _ _ | symB _ _ =>
    simp [Val.isShrDropVal] at h

theorem stateRel_absEndSharedLoanDrop_nested_sound {γt : LLBC.ThreadId} {M : CoPset}
    {bMap : Var → Option PL.BlockId} {qTargets : FracMap}
    {L_ext : Loan → Option LLBC.Loan} {S_ext : ShrCtx} {ctx : NestedResCtx GF}
    {Ω_l : State} {ρ : SemEnv Eff} {A : RegionAbs} {ℓ : Loan} {v : Val}
    {pre suf : List Val}
    (hwf : NestedReorgBaseWF Ω_l ρ) (hA : Ω_l.findAbs? A.absId = some A)
    (hvals : A.vals = pre ++ [.loanShr ℓ v] ++ suf)
    (hnoBor : ¬ Ω_l.containsBorrowShrRes ℓ) (hdrop : v.isShrDropVal = Bool.true)
    (hfreshLoan : (Ω_l.updateAbsVals A.absId (pre ++ suf)).FreshLoan ℓ)
    (huniq : Ω_l.UniqueAbsAt A.absId)
    (hborHasLoan : ∀ ℓ', v.containsBorrowShrRes ℓ' = Bool.true → Ω_l.containsLoanShr ℓ')
    {S_sym_ext : SymCtx} :
    OwnStateNestedBaseFrameAt (GF := GF) γt M bMap qTargets L_ext S_ext ctx Ω_l ρ S_sym_ext ⊢
      |={M}=> ⌜NestedReorgBaseWF (Ω_l.updateAbsVals A.absId (pre ++ suf)) ρ⌝ ∗
        OwnStateNestedBaseFrameAt γt M bMap qTargets L_ext S_ext ctx
          (Ω_l.updateAbsVals A.absId (pre ++ suf)) ρ S_sym_ext := by
  have hwf' := hwf.preserves_absEndSharedLoanDrop hA hvals hnoBor hdrop hfreshLoan huniq hborHasLoan
  obtain ⟨hdrop_lm, hdrop_bm, hdrop_sb, hdrop_ls, hdrop_lmt⟩ := val_isShrDropVal_lift_props hdrop
  let A' : RegionAbs := { A with vals := pre ++ suf }
  let Ω_r : State := Ω_l.updateAbsVals A.absId (pre ++ suf)
  have hmemA := List.mem_of_find?_eq_some hA
  have hnd_r : (Ω_r.abs.map RegionAbs.absId).Nodup := hwf'.wf.allUniqueAbs
  have hmemA' : A' ∈ Ω_r.abs := List.mem_map.mpr ⟨A, hmemA, by simp [A']⟩
  have hsub : ∀ u ∈ pre ++ suf, u ∈ A.vals := fun u hu => by
    rw [hvals]
    rcases List.mem_append.mp hu with hp | hs
    · exact List.mem_append_left _ (List.mem_append_left _ hp)
    · exact List.mem_append_right _ hs
  have hA_ls : A.containsLoanShr ℓ = Bool.true := by
    simp [RegionAbs.containsLoanShr, hvals, Val.containsLoanShr]
  have hlsA : ∀ ℓ', ℓ' ≠ ℓ → A.containsLoanShr ℓ' = Bool.true → A'.containsLoanShr ℓ' = Bool.true := by
    intro ℓ' hne hc
    simp only [RegionAbs.containsLoanShr, List.any_eq_true] at hc ⊢
    rcases hc with ⟨z, hz, hcz⟩
    rw [hvals] at hz
    rcases List.mem_append.mp hz with hm | hs
    · rcases List.mem_append.mp hm with hp | hp
      · exact ⟨z, List.mem_append_left _ hp, hcz⟩
      · simp only [List.mem_singleton] at hp; subst hp
        simp [Val.containsLoanShr, hdrop_ls ℓ'] at hcz
        exact False.elim (hne hcz)
    · exact ⟨z, List.mem_append_right _ hs, hcz⟩
  have hlsA_rev : ∀ ℓ', A'.containsLoanShr ℓ' = Bool.true → A.containsLoanShr ℓ' = Bool.true := by
    intro ℓ' hc
    simp only [RegionAbs.containsLoanShr, List.any_eq_true] at hc ⊢
    rcases hc with ⟨z, hz, hcz⟩
    exact ⟨z, hsub z hz, hcz⟩
  have hstep : ∀ ℓ' w_s, ℓ' ≠ ℓ → Ω_l.findSharedLoanVal? ℓ' = some w_s →
      Ω_r.findSharedLoanVal? ℓ' = some w_s := by
    intro ℓ' w_s hne hfw
    rw [State.findSharedLoanVal?_eq_some_iff (hwf.uniqueLoanShr ℓ')] at hfw
    rw [State.findSharedLoanVal?_eq_some_iff (hwf'.uniqueLoanShr ℓ')]
    rcases hfw with ⟨id₀, z₀, hg₀, hfz⟩ | ⟨A₀, hA₀, z₀, hz₀, hfz⟩
    · exact .inl ⟨id₀, z₀, hg₀, hfz⟩
    · by_cases hBid : A₀.absId = A.absId
      · have hBA := abs_eq_of_nodup_absId hwf.wf.allUniqueAbs hA₀ hmemA hBid
        subst A₀
        rw [hvals] at hz₀
        rcases List.mem_append.mp hz₀ with hm | hs
        · rcases List.mem_append.mp hm with hp | hp
          · exact .inr ⟨A', hmemA', z₀, List.mem_append_left _ hp, hfz⟩
          · simp only [List.mem_singleton] at hp; subst hp
            have hnone : (Val.loanShr ℓ v).findSharedLoan? ℓ' = none :=
              findSharedLoan?_eq_none_of_contains_false_lift
                (by simp [Val.containsLoanShr, hdrop_ls ℓ']; exact hne)
            rw [hnone] at hfz; cases hfz
        · exact .inr ⟨A', hmemA', z₀, List.mem_append_right _ hs, hfz⟩
      · exact .inr ⟨A₀, List.mem_map.mpr ⟨A₀, hA₀, by simp [hBid]⟩, z₀, hz₀, hfz⟩
  have hrev : ∀ ℓ' w_s', Ω_r.findSharedLoanVal? ℓ' = some w_s' →
      ℓ' ≠ ℓ ∧ Ω_l.findSharedLoanVal? ℓ' = some w_s' := by
    intro ℓ' w_s' hfw'
    have hne : ℓ' ≠ ℓ := fun he => by
      subst he
      have hcl' : Ω_r.containsLoanShr ℓ' := by
        rcases (State.findSharedLoanVal?_eq_some_iff (hwf'.uniqueLoanShr ℓ')).mp hfw' with
          ⟨id₀, z₀, hg₀, hfz⟩ | ⟨B, hB, z₀, hz₀, hfz⟩
        · exact .inl ⟨id₀, z₀, hg₀, by
            cases hc : z₀.containsLoanShr ℓ' with
            | false => rw [findSharedLoan?_eq_none_of_contains_false_lift hc] at hfz; cases hfz
            | true => rfl⟩
        · exact .inr ⟨B, hB, List.any_eq_true.mpr ⟨z₀, hz₀, by
            cases hc : z₀.containsLoanShr ℓ' with
            | false => rw [findSharedLoan?_eq_none_of_contains_false_lift hc] at hfz; cases hfz
            | true => rfl⟩⟩
      exact hfreshLoan (State.containsLoan_of_containsLoanShr hcl')
    refine ⟨hne, ?_⟩
    rw [State.findSharedLoanVal?_eq_some_iff (hwf'.uniqueLoanShr ℓ')] at hfw'
    rw [State.findSharedLoanVal?_eq_some_iff (hwf.uniqueLoanShr ℓ')]
    rcases hfw' with ⟨id₀, z₀, hg₀, hfz⟩ | ⟨B, hB, z₀, hz₀, hfz⟩
    · exact .inl ⟨id₀, z₀, hg₀, hfz⟩
    · rcases List.mem_map.mp hB with ⟨B₀, hB₀, rfl⟩
      by_cases hBid : B₀.absId = A.absId
      · have hBA := abs_eq_of_nodup_absId hwf.wf.allUniqueAbs hB₀ hmemA hBid
        subst B₀; simp only [beq_self_eq_true, ↓reduceIte] at hz₀
        exact .inr ⟨A, hmemA, z₀, hsub z₀ hz₀, hfz⟩
      · simp only [beq_false_of_ne hBid, Bool.false_eq_true, ↓reduceIte] at hz₀
        exact .inr ⟨B₀, hB₀, z₀, hz₀, hfz⟩
  have hmutA : regionAbsLoanMutTys A' = regionAbsLoanMutTys A := by
    simp [regionAbsLoanMutTys, A', hvals, activeLoanMutTys, hdrop_lm]
  have hborA : regionAbsBorrowMutTys A' = regionAbsBorrowMutTys A := by
    simp [regionAbsBorrowMutTys, A', hvals, activeBorrowMutTys, hdrop_bm]
  have hbrTopA : ∀ ℓ', A'.containsTopBorrowShrRes ℓ' = A.containsTopBorrowShrRes ℓ' := fun ℓ' => by
    simp [RegionAbs.containsTopBorrowShrRes, A', hvals, Val.containsTopBorrowShrRes]
  have hsb_perm_vals : ((pre ++ suf).flatMap valAllSymBs).Perm (A.vals.flatMap valAllSymBs) := by
    rw [hvals]
    simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      valAllSymBs, hdrop_sb]
    exact .refl _
  have hsb_perm : (stateValSymBs Ω_r).Perm (stateValSymBs Ω_l) := by
    dsimp only [stateValSymBs, Ω_r, State.updateAbsVals]
    refine List.Perm.append_left _ ?_
    have hnd_l : (Ω_l.abs.map RegionAbs.absId).Nodup := hwf.wf.allUniqueAbs
    have hmemA_l := hmemA
    generalize Ω_l.abs = abs at hnd_l hmemA_l
    induction abs with
    | nil => cases hmemA_l
    | cons B Bs ih =>
      simp only [List.map_cons, List.nodup_cons] at hnd_l
      simp only [List.map_cons, List.flatMap_cons]
      rcases List.mem_cons.mp hmemA_l with rfl | hmem_tail
      · have htail : (Bs.map (fun C => if C.absId == A.absId then { C with vals := pre ++ suf } else C)) = Bs :=
          (List.map_congr_left fun C hC => by
            have hne : C.absId ≠ A.absId := fun he => hnd_l.1 (he ▸ List.mem_map_of_mem hC)
            rw [beq_false_of_ne hne]; rfl).trans (List.map_id Bs)
        simp only [beq_self_eq_true, ↓reduceIte]
        rw [htail]
        exact List.Perm.append_right _ hsb_perm_vals
      · have hne : B.absId ≠ A.absId := fun he => hnd_l.1 (he ▸ List.mem_map_of_mem hmem_tail)
        simp only [beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte]
        exact List.Perm.append_left _ (ih hnd_l.2 hmem_tail)
  iintro Hframe
  icases OwnStateNestedBaseFrameAt.destr $$ Hframe with
    ⟨%L, %S, %S_sym, %uMap, %fracsEnv, %loanFracsEnv, %fracsReq, %fracsOut,
      %f_pool, %ls_pool, %edges, %hExt, ⟨%hp, %hedges⟩, Henv, Habs, Hpool, Hsb⟩
  rcases hp with ⟨hnd, hsb_nd, hsb_some, hproj_some, hls_nd, hcov, hpool_res, hshr_e, hshr_a,
    hqt, hS, hval, hagree, hL_ext, hS_ext, hdag⟩
  icases bigSepM_OwnIdEntry_frac_none (fun id' z' hg' =>
    Bool.eq_false_iff.mpr fun hc => hnoBor (.inl ⟨id', z', hg', hc⟩)) $$ Henv with ⟨Henv, %he_ℓ⟩
  icases bigSepL_OwnAbsEntryNested_frac_none_lift (fun B hB =>
    Bool.eq_false_iff.mpr fun hc => hnoBor (.inr ⟨B, hB, hc⟩)) $$ Habs with ⟨Habs, %ho_none⟩
  have ho_ℓ : foldAbsFrac Ω_l.abs fracsOut ℓ = none := foldAbsFrac_eq_none_of_forall ho_none
  icases (OwnAbsListNested.focus_abs hnd hmemA).mp $$ Habs with ⟨HA, Hrest⟩
  icases shrTokBag_extract_opt γt L S ℓ hls_nd hcov $$ Hpool with ⟨Htok, Hpool'⟩
  have hle_req : optQpLe (fracsReq A.absId ℓ) (f_pool ℓ) := by
    have h1 := hshr_a ℓ A hmemA hA_ls
    dsimp only [FracMap.add] at h1; rw [he_ℓ, ho_ℓ] at h1
    simpa [optQpAdd_none_right] using h1
  ihave Htok_req := optShrTok_of_optQpLe γt L S ℓ hle_req $$ Htok
  ihave HA' := OwnAbsEntryNested.deposit_req_to_rawHeld (A := A) (A' := A') ℓ rfl hmutA hborA hbrTopA
    hlsA rfl rfl (fun _ _ _ ⟨z, hz, hT⟩ => ⟨z, hsub z hz, hT⟩)
    rfl rfl (fun hs _ => hwf'.staticRegionsWF.staticWF_of_isStatic hmemA' hs) $$ Htok_req HA
  let fracsReq' : AbsId → FracMap := fun aid' =>
    if aid' == A.absId then (fun ℓ' => if ℓ' == ℓ then none else fracsReq aid' ℓ') else fracsReq aid'
  have hreq_A' : fracsReq' A.absId = fun ℓ' => if ℓ' == ℓ then none else fracsReq A.absId ℓ' := by
    simp [fracsReq']
  ihave HA'' : OwnAbsEntryNested (GF := GF) γt M L S S_sym ρ ctx (fracsReq' A.absId) (fracsOut A.absId)
      A' (edgesExtraOuts edges A.absId) (edgesExtraIns edges A.absId)
      (edgesExtraShrOuts edges A.absId) (edgesExtraShrIns edges A.absId) $$ [HA']
  · rw [hreq_A']; iexact HA'
  ihave Hrest' : OwnAbsListNested (GF := GF) γt M L S S_sym ρ ctx fracsReq' fracsOut
      (Ω_l.abs.filter fun B => B.absId != A.absId) (edgesExtraOuts edges) (edgesExtraIns edges)
      (edgesExtraShrOuts edges) (edgesExtraShrIns edges) $$ [Hrest]
  · iapply (OwnAbsListNested.congr_fracs (fun C hC => by
      have hne : C.absId ≠ A.absId := bne_iff_ne.mp (List.mem_filter.mp hC).2
      simp [fracsReq', hne]) (fun _ _ => rfl)) $$ Hrest
  ihave Habs' := (OwnAbsListNested.updateAbsVals (vals' := pre ++ suf) hnd hmemA).mpr $$ [HA'' Hrest']
  · iframe HA'' Hrest'
  let S' : ShrCtx := S.put ℓ none
  let f_pool' : FracMap := fun ℓ' => if ℓ' == ℓ then none else f_pool ℓ'
  have hS_put : ∀ ℓ', ℓ' ≠ ℓ → S' ℓ' = S ℓ' := fun ℓ' hne => ShrCtx.put_ne S none hne
  have hno_cl_env : ∀ id' w' ℓ', Ω_l id' = some w' → w'.containsLoan ℓ' = Bool.true → S' ℓ' = S ℓ' :=
    fun id' w' ℓ' hg hc => hS_put ℓ' fun he => by subst he; exact hfreshLoan (.inl ⟨id', w', hg, hc⟩)
  have hno_cl_abs : ∀ B ∈ Ω_r.abs, ∀ ℓ', B.containsLoan ℓ' = Bool.true → S' ℓ' = S ℓ' :=
    fun B hB ℓ' hc => hS_put ℓ' fun he => by subst he; exact hfreshLoan (.inr ⟨B, hB, hc⟩)
  have hft_ℓ : FracMap.add f_pool' (FracMap.add (foldEnvFrac Ω_r.env fracsEnv)
      (foldAbsFrac Ω_r.abs fracsOut)) ℓ = none := by
    have hfp : f_pool' ℓ = none := by simp [f_pool']
    have ho' : foldAbsFrac Ω_r.abs fracsOut ℓ = none := by
      dsimp only [Ω_r, State.updateAbsVals]; rw [foldAbsFrac_updateAbsVals]; exact ho_ℓ
    have he' : foldEnvFrac Ω_r.env fracsEnv ℓ = none := he_ℓ
    dsimp only [FracMap.add]; rw [hfp, he', ho']; rfl
  have hft_ne : ∀ ℓ', ℓ' ≠ ℓ →
      FracMap.add f_pool' (FracMap.add (foldEnvFrac Ω_r.env fracsEnv)
        (foldAbsFrac Ω_r.abs fracsOut)) ℓ' =
      FracMap.add f_pool (FracMap.add (foldEnvFrac Ω_l.env fracsEnv) (foldAbsFrac Ω_l.abs fracsOut)) ℓ' := by
    intro ℓ' hne
    have hfp : f_pool' ℓ' = f_pool ℓ' := by simp [f_pool', hne]
    dsimp only [FracMap.add, Ω_r, State.updateAbsVals]
    rw [hfp, foldAbsFrac_updateAbsVals]
  have hglob_no_br : ∀ ℓ' w_s, Ω_l.findSharedLoanVal? ℓ' = some w_s → w_s.containsBorrowShrRes ℓ = Bool.false :=
    fun ℓ' w_s hf => Bool.eq_false_iff.mpr fun hc => hnoBor (containsBorrowShrRes_of_findSharedLoanVal? hf hc)
  have hedges' : HandoffEdgesWF Ω_r edges := fun e he => by
    obtain ⟨⟨P, hP, hPid⟩, ⟨C, hC, hCid, hCw⟩⟩ := hedges e he
    refine ⟨⟨_, List.mem_map_of_mem hP, ?_⟩, ⟨_, List.mem_map_of_mem hC, ?_, ?_⟩⟩
    · split <;> simp [hPid]
    · split <;> simp [hCid]
    · split <;> exact hCw
  have hExt' : ExtSymCtxPin S_sym_ext S_sym Ω_r := fun σ sr hs => by
    obtain ⟨⟨B, hB, τ₀, R, hp₀⟩, hnopl, hnv, hS₀⟩ := hExt σ sr hs
    refine ⟨⟨_, List.mem_map_of_mem hB, τ₀, R, by split <;> exact hp₀⟩,
      fun C hC p hpc hpl => ?_, ?_, hS₀⟩
    · rcases List.mem_map.mp hC with ⟨C₀, hC₀, rfl⟩
      split at hpc <;> exact hnopl C₀ hC₀ p hpc hpl
    · intro hc
      apply hnv
      rcases EnvStateITree.containsValsSym_updateAbsVals hc with ⟨x, hx, hcx⟩ | hΩ
      · refine .inr ⟨A, hmemA, ?_⟩
        simp only [RegionAbs.containsValsSym, List.any_eq_true]
        exact ⟨x, hsub x hx, hcx⟩
      · exact hΩ
  imodintro
  isplitl []; · ipureintro; exact hwf'
  unfold OwnStateNestedBaseFrameAt OwnStateNested
  iexists L, S', S_sym, uMap, fracsEnv, loanFracsEnv, fracsReq', fracsOut, f_pool', ls_pool
  isplitl []; · ipureintro; exact hExt'
  iexists edges
  isplitl []
  · ipureintro
    refine ⟨⟨hnd_r, hsb_perm.nodup_iff.mpr hsb_nd, fun σ hm => hsb_some σ (hsb_perm.subset hm),
      fun B hB p hp hnp => ?_, hls_nd, fun ℓ' hs => ?_, fun ℓ' hc' => ?_, fun ℓ' hex => ?_,
      fun ℓ' B hB hc' => ?_, fun ℓ' q' hq => ?_, fun ℓ' hs => ?_, fun ℓ' w_s' hfw' => ?_,
      fun ℓ' u_pl hv_s hq hS' => ?_, fun ℓ' ℓ_pl hLe => ?_, fun ℓ' us hSe => ?_,
      updateAbsVals_dag_lift (aid := A.absId) (vals' := pre ++ suf) hdag⟩, hedges'⟩
    · rcases List.mem_map.mp hB with ⟨B₀, hB₀, rfl⟩
      split at hp <;> exact hproj_some B₀ hB₀ p hp hnp
    · by_cases he : ℓ' = ℓ
      · subst he; simp [f_pool'] at hs
      · exact hcov ℓ' (by simpa [f_pool', he] using hs)
    · have hne : ℓ' ≠ ℓ := fun he => hfreshLoan (he ▸ State.containsLoan_of_containsLoanShr hc')
      have hc : Ω_l.containsLoanShr ℓ' := by
        rcases hc' with ⟨id₀, z₀, hg₀, hcz⟩ | ⟨B, hB, hcz⟩
        · exact .inl ⟨id₀, z₀, hg₀, hcz⟩
        · rcases List.mem_map.mp hB with ⟨B₀, hB₀, rfl⟩
          by_cases hBid : B₀.absId = A.absId
          · have hBA := abs_eq_of_nodup_absId hwf.wf.allUniqueAbs hB₀ hmemA hBid
            subst B₀; simp only [beq_self_eq_true, ↓reduceIte] at hcz
            exact .inr ⟨A, hmemA, hlsA_rev ℓ' hcz⟩
          · simp only [beq_false_of_ne hBid, Bool.false_eq_true, ↓reduceIte] at hcz
            exact .inr ⟨B₀, hB₀, hcz⟩
      simpa [f_pool', hne] using hpool_res ℓ' hc
    · have hne : ℓ' ≠ ℓ := fun he => hfreshLoan (he ▸ State.containsLoan_of_containsLoanShr (.inl hex))
      rw [hft_ne ℓ' hne]; exact hshr_e ℓ' hex
    · have hne : ℓ' ≠ ℓ := fun he => hfreshLoan (he ▸ State.containsLoan_of_containsLoanShr (.inr ⟨B, hB, hc'⟩))
      rw [hft_ne ℓ' hne]
      rcases List.mem_map.mp hB with ⟨B₀, hB₀, rfl⟩
      by_cases hBid : B₀.absId = A.absId
      · have hBA := abs_eq_of_nodup_absId hwf.wf.allUniqueAbs hB₀ hmemA hBid
        subst B₀
        have hreq_eq : fracsReq' A.absId ℓ' = fracsReq A.absId ℓ' := by simp [fracsReq', hne]
        simpa [hreq_eq] using hshr_a ℓ' A hmemA (hlsA_rev ℓ' (by simpa using hc'))
      · simp only [beq_false_of_ne hBid, Bool.false_eq_true, ↓reduceIte] at hc' ⊢
        simpa [fracsReq', hBid] using hshr_a ℓ' B₀ hB₀ hc'
    · obtain ⟨hbr₀, hns₀, hft₀⟩ := hqt ℓ' q' hq
      have hne : ℓ' ≠ ℓ := fun he => hnoBor (he ▸ hbr₀)
      have hbr' : Ω_r.containsBorrowShrRes ℓ' := by
        rcases hbr₀ with ⟨id₀, z₀, hg₀, hcz⟩ | ⟨B₀, hB₀, hcz⟩
        · exact .inl ⟨id₀, z₀, hg₀, hcz⟩
        · by_cases hBid : B₀.absId = A.absId
          · have hBA := abs_eq_of_nodup_absId hwf.wf.allUniqueAbs hB₀ hmemA hBid
            subst B₀
            simp only [RegionAbs.containsBorrowShrRes, List.any_eq_true] at hcz
            obtain ⟨z, hz, hcz⟩ := hcz
            rw [hvals] at hz
            rcases List.mem_append.mp hz with hm | hs
            · rcases List.mem_append.mp hm with hp | hp
              · exact .inr ⟨A', hmemA', List.any_eq_true.mpr ⟨z, List.mem_append_left _ hp, hcz⟩⟩
              · simp only [List.mem_singleton] at hp; subst hp
                exact False.elim (hns₀ (hborHasLoan ℓ' (by simpa [Val.containsBorrowShrRes] using hcz)))
            · exact .inr ⟨A', hmemA', List.any_eq_true.mpr ⟨z, List.mem_append_right _ hs, hcz⟩⟩
          · exact .inr ⟨B₀, List.mem_map.mpr ⟨B₀, hB₀, by simp [hBid]⟩, hcz⟩
      have hns' : ¬ Ω_r.containsLoanShr ℓ' := fun hc' => by
        rcases hc' with ⟨id₀, z₀, hg₀, hcz⟩ | ⟨B, hB, hcz⟩
        · exact hns₀ (.inl ⟨id₀, z₀, hg₀, hcz⟩)
        · rcases List.mem_map.mp hB with ⟨B₀, hB₀, rfl⟩
          by_cases hBid : B₀.absId = A.absId
          · have hBA := abs_eq_of_nodup_absId hwf.wf.allUniqueAbs hB₀ hmemA hBid
            subst B₀; exact hns₀ (.inr ⟨A, hmemA, hlsA_rev ℓ' (by simpa using hcz)⟩)
          · simp only [beq_false_of_ne hBid, Bool.false_eq_true, ↓reduceIte] at hcz
            exact hns₀ (.inr ⟨B₀, hB₀, hcz⟩)
      exact ⟨hbr', hns', by rw [hft_ne ℓ' hne]; exact hft₀⟩
    · have hne : ℓ' ≠ ℓ := fun he => by subst he; rw [hft_ℓ] at hs; simp at hs
      rw [hft_ne ℓ' hne] at hs; simpa [S', ShrCtx.put_ne S none hne] using hS ℓ' hs
    · obtain ⟨hne, hfw⟩ := hrev ℓ' w_s' hfw'
      obtain ⟨u_pl, hv_s, hSℓ', hns, hvm⟩ := hval ℓ' w_s' hfw
      have hfr_ws' : w_s'.containsLoanShr ℓ = Bool.false :=
        Bool.eq_false_iff.mpr fun hc => hfreshLoan (State.containsLoan_of_containsLoanShr (by
          rcases (State.findSharedLoanVal?_eq_some_iff (hwf'.uniqueLoanShr ℓ')).mp hfw' with
            ⟨id₀, z₀, hg₀, hfz⟩ | ⟨B, hB, z₀, hz₀, hfz⟩
          · exact .inl ⟨id₀, z₀, hg₀, val_containsLoanShr_sub_of_findSharedLoan?_lift hfz hc⟩
          · exact .inr ⟨B, hB, List.any_eq_true.mpr ⟨z₀, hz₀, val_containsLoanShr_sub_of_findSharedLoan?_lift hfz hc⟩⟩))
      refine ⟨u_pl, hv_s, by rw [hS_put ℓ' hne]; exact hSℓ', hns, ?_⟩
      exact valMatchesLLBCShr_put_none_lift hvm hfr_ws' (hglob_no_br ℓ' w_s' hfw)
    · have hne : ℓ' ≠ ℓ := fun he => by subst he; simp [S'] at hS'
      rw [hS_put ℓ' hne] at hS'
      obtain ⟨w_s, hfw, hev⟩ := hagree ℓ' u_pl hv_s hq hS'
      have hev_step := evalVal_of_update_endLoanShr_lift (ℓ := ℓ) (v := v)
        (fun ℓ'' w'' hne'' hfw'' => .inl (hstep ℓ'' w'' hne'' hfw'')) hglob_no_br
        hev (hglob_no_br ℓ' w_s hfw)
      exact ⟨w_s, hstep ℓ' w_s hne hfw, hev_step.1⟩
    · obtain ⟨hcl₀, hnls₀, hnms₀, hL₀⟩ := hL_ext ℓ' ℓ_pl hLe
      have hne : ℓ' ≠ ℓ := fun he => hnls₀ (he ▸ .inr ⟨A, hmemA, hA_ls⟩)
      refine ⟨?_, fun hc' => ?_, fun hc' => ?_, hL₀⟩
      · rcases hcl₀ with ⟨id₀, z₀, hg₀, hcz⟩ | ⟨B₀, hB₀, hcz⟩
        · exact .inl ⟨id₀, z₀, hg₀, hcz⟩
        · by_cases hBid : B₀.absId = A.absId
          · have hBA := abs_eq_of_nodup_absId hwf.wf.allUniqueAbs hB₀ hmemA hBid
            subst B₀
            simp only [RegionAbs.containsLoan, RegionAbs.containsValsLoan, Bool.or_eq_true] at hcz
            rcases hcz with hv_c | hkp_c
            · rw [List.any_eq_true] at hv_c
              obtain ⟨z, hz, hcz⟩ := hv_c
              rw [hvals] at hz
              rcases List.mem_append.mp hz with hm | hs
              · rcases List.mem_append.mp hm with hp | hp
                · exact .inr ⟨A', hmemA', by
                    simp only [RegionAbs.containsLoan, RegionAbs.containsValsLoan, Bool.or_eq_true, List.any_eq_true]
                    exact .inl ⟨z, List.mem_append_left _ hp, hcz⟩⟩
                · simp only [List.mem_singleton] at hp; subst hp
                  rw [Val.containsLoan_iff_four] at hcz
                  rcases hcz with hcs | hcb | hcm | hcbm
                  · simp [Val.containsLoanShr, hdrop_ls ℓ'] at hcs; exact False.elim (hne hcs)
                  · exact False.elim (hnls₀ (hborHasLoan ℓ' (by simpa [Val.containsBorrowShrRes] using hcb)))
                  · simp [Val.containsLoanMut, hdrop_lmt ℓ'] at hcm
                  · simp [Val.containsBorrowMut, Val.isShrDropVal_containsBorrowMut_false hdrop ℓ'] at hcbm
              · exact .inr ⟨A', hmemA', by
                  simp only [RegionAbs.containsLoan, RegionAbs.containsValsLoan, Bool.or_eq_true, List.any_eq_true]
                  exact .inl ⟨z, List.mem_append_right _ hs, hcz⟩⟩
            · refine .inr ⟨A', hmemA', ?_⟩
              simp only [RegionAbs.containsLoan, Bool.or_eq_true]; exact .inr hkp_c
          · exact .inr ⟨B₀, List.mem_map.mpr ⟨B₀, hB₀, by simp [hBid]⟩, hcz⟩
      · exact hnls₀ (by
          rcases hc' with ⟨id₀, z₀, hg₀, hcz⟩ | ⟨B, hB, hcz⟩
          · exact .inl ⟨id₀, z₀, hg₀, hcz⟩
          · rcases List.mem_map.mp hB with ⟨B₀, hB₀, rfl⟩
            by_cases hBid : B₀.absId = A.absId
            · have hBA := abs_eq_of_nodup_absId hwf.wf.allUniqueAbs hB₀ hmemA hBid
              subst B₀; exact .inr ⟨A, hmemA, hlsA_rev ℓ' (by simpa using hcz)⟩
            · simp only [beq_false_of_ne hBid, Bool.false_eq_true, ↓reduceIte] at hcz
              exact .inr ⟨B₀, hB₀, hcz⟩)
      · exact hnms₀ (by
          rcases hc' with ⟨id₀, z₀, hg₀, hcz⟩ | ⟨B, hB, hcz⟩
          · exact .inl ⟨id₀, z₀, hg₀, hcz⟩
          · rcases List.mem_map.mp hB with ⟨B₀, hB₀, rfl⟩
            by_cases hBid : B₀.absId = A.absId
            · have hBA := abs_eq_of_nodup_absId hwf.wf.allUniqueAbs hB₀ hmemA hBid
              subst B₀
              simp only [RegionAbs.containsLoanMut, List.any_eq_true] at hcz ⊢
              rcases hcz with ⟨z, hz, hcz⟩
              simp only [beq_self_eq_true, ↓reduceIte] at hz
              exact .inr ⟨A, hmemA, List.any_eq_true.mpr ⟨z, hsub z hz, hcz⟩⟩
            · simp only [beq_false_of_ne hBid, Bool.false_eq_true, ↓reduceIte] at hcz
              exact .inr ⟨B₀, hB₀, hcz⟩)
    · obtain ⟨hq_some, hS_eq⟩ := hS_ext ℓ' us hSe
      obtain ⟨q', hq'⟩ := Option.isSome_iff_exists.mp hq_some
      have hne : ℓ' ≠ ℓ := fun he => hnoBor (he ▸ (hqt ℓ' q' hq').1)
      exact ⟨hq_some, by rw [hS_put ℓ' hne]; exact hS_eq⟩
  · isplitl [Henv]
    · dsimp only [Ω_r, State.updateAbsVals]
      iapply (BI.BigSepM.bigSepM_mono fun {id' w'} hg =>
        OwnIdEntry.congr_shrCtx fun ℓ' hc => hno_cl_env id' w' ℓ' hg hc) $$ Henv
    isplitl [Habs']
    · dsimp only [Ω_r, State.updateAbsVals] at hno_cl_abs ⊢
      iapply (OwnAbsListNested.congr_shrCtx hno_cl_abs) $$ Habs'
    isplitl [Hpool']
    · iapply (shrTokBag_congr_shrCtx fun ℓ' _ hs =>
        (hS_put ℓ' fun he => by subst he; simp at hs).symm) $$ Hpool'
    · iapply (symRawShrBagOf_perm hsb_perm).mpr; iexact Hsb

private theorem stateRel_updateAbsVals_agree_nested_lift {γt : LLBC.ThreadId} {M : CoPset}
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
    (hcompat : FindSharedLoanCompatLift2 ρ.vars Ω_l (Ω_l.updateAbsVals A.absId vals'))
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
  let Ω_r := Ω_l.updateAbsVals A.absId vals'
  let A' : RegionAbs := { A with vals := vals' }
  have hmemA := List.mem_of_find?_eq_some hA
  have hnd : (Ω_l.abs.map RegionAbs.absId).Nodup := by
    have h := hwf'.wf.allUniqueAbs
    dsimp only [State.AllUniqueAbs, State.updateAbsVals] at h
    rw [List.map_map] at h
    have hmap_eq : (Ω_l.abs.map (RegionAbs.absId ∘ fun B => if B.absId == A.absId then { B with vals := vals' } else B)) =
        Ω_l.abs.map RegionAbs.absId :=
      List.map_congr_left fun B _ => by dsimp only [Function.comp_def]; split <;> rfl
    rwa [hmap_eq] at h
  have hsb_perm : (stateValSymBs Ω_r).Perm (stateValSymBs Ω_l) := by
    dsimp only [stateValSymBs, Ω_r, State.updateAbsVals]
    refine List.Perm.append_left _ ?_
    have hnd_l := hnd
    generalize Ω_l.abs = abs at hnd_l hmemA
    induction abs with
    | nil => cases hmemA
    | cons B Bs ih =>
      simp only [List.map_cons, List.nodup_cons] at hnd_l
      simp only [List.map_cons, List.flatMap_cons]
      rcases List.mem_cons.mp hmemA with rfl | hmem_tail
      · have htail : (Bs.map (fun C => if C.absId == A.absId then { C with vals := vals' } else C)) = Bs :=
          (List.map_congr_left fun C hC => by
            have hne : C.absId ≠ A.absId := fun he => hnd_l.1 (he ▸ List.mem_map_of_mem hC)
            rw [beq_false_of_ne hne]; rfl).trans (List.map_id Bs)
        simp only [beq_self_eq_true, ↓reduceIte]
        rw [htail]
        exact List.Perm.append_right _ hperm
      · have hne : B.absId ≠ A.absId := fun he => hnd_l.1 (he ▸ List.mem_map_of_mem hmem_tail)
        simp only [beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte]
        exact List.Perm.append_left _ (ih hnd_l.2 hmem_tail)
  have hmem_map_eq : ∀ {P : RegionAbs → Bool},
      (P A' = P A) →
      Iff (∃ B ∈ Ω_r.abs, P B = Bool.true) (∃ B ∈ Ω_l.abs, P B = Bool.true) := by
    intro P hP
    constructor
    · rintro ⟨B, hB, hPB⟩
      rcases List.mem_map.mp hB with ⟨B₀, hB₀, rfl⟩
      by_cases hBid : B₀.absId = A.absId
      · have hBA := abs_eq_of_nodup_absId hnd hB₀ hmemA hBid
        subst B₀; exact ⟨A, hmemA, hP.symm.trans (by simpa using hPB)⟩
      · simp only [beq_false_of_ne hBid, Bool.false_eq_true, ↓reduceIte] at hPB
        exact ⟨B₀, hB₀, hPB⟩
    · rintro ⟨B₀, hB₀, hPB₀⟩
      by_cases hBid : B₀.absId = A.absId
      · have hBA := abs_eq_of_nodup_absId hnd hB₀ hmemA hBid
        subst B₀; exact ⟨A', List.mem_map.mpr ⟨A, hmemA, by simp [A']⟩, hP.trans hPB₀⟩
      · exact ⟨B₀, List.mem_map.mpr ⟨B₀, hB₀, by simp [hBid]⟩, hPB₀⟩
  iintro Hframe
  icases OwnStateNestedBaseFrameAt.destr $$ Hframe with
    ⟨%L, %S, %S_sym, %uMap, %fracsEnv, %loanFracsEnv, %fracsReq, %fracsOut,
      %f_pool, %ls_pool, %edges, %hExt, ⟨%hp, %hedges⟩, Henv, Habs, Hpool, Hsb⟩
  rcases hp with ⟨_, hsb_nd, hsb_some, hproj_some, hls_nd, hcov, hpool_res, hshr_e, hshr_a,
    hqt, hS, hval, hagree, hL_ext, hS_ext, hdag⟩
  icases (OwnAbsListNested.focus_abs hnd hmemA).mp $$ Habs with ⟨HA, Hrest⟩
  icases OwnAbsEntryNested.extract_dom $$ HA with ⟨HA, ⟨%hq_dom, _⟩⟩
  ihave HA' := OwnAbsEntryNested.congr_abs (A := A) (A' := A')
    rfl hmut hbor hbshrTop (fun ℓ hs => by rw [hlshr ℓ]; exact hq_dom ℓ hs) rfl rfl htrip
    rfl rfl (fun hs _ => hwf'.staticRegionsWF.staticWF_of_isStatic
      (List.mem_map.mpr ⟨A, hmemA, by simp [A']⟩) hs) $$ HA
  ihave Habs' := (OwnAbsListNested.updateAbsVals (vals' := vals') hnd hmemA).mpr $$ [HA' Hrest]
  · iframe HA' Hrest
  have hExt' : ExtSymCtxPin S_sym_ext S_sym Ω_r := fun σ sr hs => by
    obtain ⟨⟨B, hB, τ₀, R, hp₀⟩, hnopl, hnv, hS⟩ := hExt σ sr hs
    refine ⟨⟨_, List.mem_map_of_mem hB, τ₀, R, by split <;> exact hp₀⟩,
      fun C hC p hpc hpl => ?_, hvals_nosym σ ⟨B, hB, τ₀, R, hp₀⟩ hnv, hS⟩
    rcases List.mem_map.mp hC with ⟨C₀, hC₀, rfl⟩
    split at hpc <;> exact hnopl C₀ hC₀ p hpc hpl
  have hedges' : HandoffEdgesWF Ω_r edges := fun e he => by
    obtain ⟨⟨P, hP, hPid⟩, ⟨C, hC, hCid, hCw⟩⟩ := hedges e he
    refine ⟨⟨_, List.mem_map_of_mem hP, ?_⟩, ⟨_, List.mem_map_of_mem hC, ?_, ?_⟩⟩
    · split <;> simp [hPid]
    · split <;> simp [hCid]
    · split <;> exact hCw
  have hcl_s : ∀ ℓ, Ω_r.containsLoanShr ℓ ↔ Ω_l.containsLoanShr ℓ := fun ℓ =>
    or_congr .rfl (hmem_map_eq (P := RegionAbs.containsLoanShr ℓ) (hlshr ℓ))
  have hbr_s : ∀ ℓ, Ω_r.containsBorrowShrRes ℓ ↔ Ω_l.containsBorrowShrRes ℓ := fun ℓ =>
    or_congr .rfl (hmem_map_eq (P := RegionAbs.containsBorrowShrRes ℓ) (hbshr ℓ))
  have hclm_s : ∀ ℓ, Ω_r.containsLoanMut ℓ ↔ Ω_l.containsLoanMut ℓ := fun ℓ =>
    or_congr .rfl (hmem_map_eq (P := RegionAbs.containsLoanMut ℓ) (hlmut ℓ))
  have hcl_all : ∀ ℓ, Ω_r.containsLoan ℓ ↔ Ω_l.containsLoan ℓ := fun ℓ =>
    or_congr .rfl (hmem_map_eq (P := RegionAbs.containsLoan ℓ) (hloan_eq ℓ))
  have hfo_eq : foldAbsFrac Ω_r.abs fracsOut = foldAbsFrac Ω_l.abs fracsOut := by
    dsimp only [Ω_r, State.updateAbsVals]; exact foldAbsFrac_updateAbsVals fracsOut A.absId vals'
  isplitl []; · ipureintro; exact hwf'
  unfold OwnStateNestedBaseFrameAt OwnStateNested
  iexists L, S, S_sym, uMap, fracsEnv, loanFracsEnv, fracsReq, fracsOut, f_pool, ls_pool
  isplitl []; · ipureintro; exact hExt'
  iexists edges
  isplitl []
  · ipureintro
    refine ⟨⟨hwf'.wf.allUniqueAbs, hsb_perm.nodup_iff.mpr hsb_nd,
      fun σ hm => hsb_some σ (hsb_perm.subset hm),
      fun B hB p hp hnp => ?_, hls_nd, hcov,
      fun ℓ hc => hpool_res ℓ ((hcl_s ℓ).mp hc),
      fun ℓ hex => by
        dsimp only [Ω_r, State.updateAbsVals] at hex ⊢
        rw [foldAbsFrac_updateAbsVals]; exact hshr_e ℓ hex,
      fun ℓ B hB hc => ?_,
      fun ℓ q hq => by
        obtain ⟨hbr₀, hns₀, hft₀⟩ := hqt ℓ q hq
        refine ⟨(hbr_s ℓ).mpr hbr₀, fun hc => hns₀ ((hcl_s ℓ).mp hc), ?_⟩
        dsimp only [Ω_r, State.updateAbsVals]; rw [foldAbsFrac_updateAbsVals]; exact hft₀,
      fun ℓ hs => by
        dsimp only [Ω_r, State.updateAbsVals] at hs
        rw [foldAbsFrac_updateAbsVals] at hs
        exact hS ℓ hs,
      fun ℓ v_shr' hf' => ?_,
      hagree_step hagree,
      fun ℓ ℓ_pl hLe => by
        obtain ⟨hc₀, hns₀, hnm₀, hL₀⟩ := hL_ext ℓ ℓ_pl hLe
        exact ⟨(hcl_all ℓ).mpr hc₀, fun hc => hns₀ ((hcl_s ℓ).mp hc), fun hc => hnm₀ ((hclm_s ℓ).mp hc), hL₀⟩,
      hS_ext,
      updateAbsVals_dag_lift (aid := A.absId) (vals' := vals') hdag⟩, hedges'⟩
    · rcases List.mem_map.mp hB with ⟨B₀, hB₀, rfl⟩
      split at hp <;> exact hproj_some B₀ hB₀ p hp hnp
    · dsimp only [Ω_r, State.updateAbsVals]
      rw [foldAbsFrac_updateAbsVals]
      rcases List.mem_map.mp hB with ⟨B₀, hB₀, rfl⟩
      by_cases hBid : B₀.absId = A.absId
      · have hBA := abs_eq_of_nodup_absId hnd hB₀ hmemA hBid
        subst B₀; simpa using hshr_a ℓ A hmemA ((hlshr ℓ) ▸ (by simpa using hc))
      · simp only [beq_false_of_ne hBid, Bool.false_eq_true, ↓reduceIte] at hc ⊢
        exact hshr_a ℓ B₀ hB₀ hc
    · obtain ⟨v_shr, hf, htr⟩ := hcompat.2.2 ℓ v_shr' hf'
      obtain ⟨u_pl, hv_s, hSℓ, hns, hm⟩ := hval ℓ v_shr hf
      exact ⟨u_pl, hv_s, hSℓ, hns, htr hm⟩
  · isplitl [Henv]; · dsimp only [Ω_r, State.updateAbsVals]; iexact Henv
    isplitl [Habs']; · dsimp only [Ω_r, State.updateAbsVals]; iexact Habs'
    isplitl [Hpool]; · iexact Hpool
    · iapply (symRawShrBagOf_perm hsb_perm).mpr; iexact Hsb

theorem stateRel_toSymbolic_nested_sound {γt : LLBC.ThreadId} {M : CoPset} {R : Type}
    {bMap : Var → Option PL.BlockId} {qTargets : FracMap}
    {L_ext : Loan → Option LLBC.Loan} {S_ext : ShrCtx} {ctx : NestedResCtx GF}
    {Ω_l Ω_r : State} {ρ : SemEnv Eff} {h : Hole} {v : Val} {σ : SymId} {τ : Ty}
    {f_v : SemEnv Eff → LeanDev.ITree.ITree (LeanDev.ITree.BaseE ⊕ₑ Eff) DataVal}
    {k_r : SemEnv Eff → LeanDev.ITree.ITree (LeanDev.ITree.BaseE ⊕ₑ Eff) R}
    {Φ_fail : LeanDev.ITree.Iris.FailPost GF} {Φ : R → IProp GF}
    (hwf : NestedReorgBaseWF Ω_l ρ) (hlook : Ω_l.lookup h = some v) (hplain : v.isPlainVal = Bool.true)
    (hfresh : Ω_l.FreshSym σ) (hupd : Ω_l.update h (.sym σ τ) = some Ω_r)
    (he : HoleOrValITree Ω_l h v f_v) (hsize : v.sizeof = τ.sizeof)
    (hty : v.ty = τ) (huniq : h.UniqueAbsIn Ω_l) {S_sym_ext : SymCtx} :
    OwnStateNestedBaseFrameAt (GF := GF) γt M bMap qTargets L_ext S_ext ctx Ω_l ρ S_sym_ext -∗
      LeanDev.ITree.Iris.wpMWithFail M Φ_fail
        (LeanDev.ITree.ITree.bind (f_v ρ) fun hv => k_r (ρ.setVar (.sym σ) hv)) Φ ={M}=∗
      ∃ ρ', ⌜NestedReorgBaseWF Ω_r ρ'⌝ ∗
        OwnStateNestedBaseFrameAt γt M bMap qTargets L_ext S_ext ctx Ω_r ρ' S_sym_ext ∗
        LeanDev.ITree.Iris.wpMWithFail M Φ_fail (k_r ρ') Φ := by
  obtain ⟨hv, hev_hu, hty_hv⟩ := evalValData_of_isPlainVal hplain fun σ₀ τ₀ hc =>
    hwf.symWT σ₀ τ₀ (stateContainsSymWithTy_of_lookup hlook hc)
  rw [hty] at hty_hv
  let ρ' := ρ.setVar (.sym σ) hv
  have hwf' := hwf.preserves_toSymbolic hlook hplain hfresh hupd he hsize hty huniq hty_hv
  have hρ_old : ∀ σ', σ' ≠ σ → ρ'.vars.lookup? (.sym σ') = ρ.vars.lookup? (.sym σ') := fun σ' hne => by
    simp [ρ', SemEnv.setVar, DataEnv.lookup?_set, hne]
  have hev_ρ' : EvalValData Ω_l ρ'.vars v (some hv) := hev_hu.congr_sym
    (fun σ' hcs hf => hf (state_containsSym_of_lookup_lift hlook hcs))
    (fun σ' hnf => (hρ_old σ' (fun he => hnf (he ▸ hfresh))).symm)
  obtain ⟨hpl_lm, hpl_bm, hpl_br⟩ := plainVal_no_refs_lift hplain
  have hsb_v_nil : valAllSymBs v = [] :=
    valAllSymBs_eq_nil_of_hasNoBorrows (by
      have hnb : ∀ w : Val, w.isPlainVal = Bool.true → w.hasNoBorrows = Bool.true := fun w hw => by
        induction w <;> simp_all [Val.isPlainVal, Val.hasNoBorrows]
      exact hnb v hplain)
  iintro Hframe Hwp
  ihave Hframe_ρ' : OwnStateNestedBaseFrameAt (GF := GF) γt M bMap qTargets L_ext S_ext ctx Ω_l ρ' S_sym_ext $$ [Hframe]
  · icases OwnStateNestedBaseFrameAt.destr $$ Hframe with
      ⟨%L, %S, %S_sym, %uMap, %fracsEnv, %loanFracsEnv, %fracsReq, %fracsOut,
        %f_pool, %ls_pool, %edges, %hExt, ⟨%hp, %hedges⟩, Henv, Habs, Hpool, Hsb⟩
    unfold OwnStateNestedBaseFrameAt
    iexists L, S, S_sym, uMap, fracsEnv, loanFracsEnv, fracsReq, fracsOut, f_pool, ls_pool
    isplitl []; · ipureintro; exact hExt
    iapply (OwnStateNested.congr_env
      (fun σ' hnf => hρ_old σ' (fun he => hnf (he ▸ hfresh)))
      (fun id' _ _ _ => by simp [ρ', SemEnv.getVar, SemEnv.setVar, DataEnv.lookup?_set])
      (fun _ _ => by split <;> rfl))
    unfold OwnStateNested
    iexists edges
    isplitl []; · ipureintro; exact ⟨hp, hedges⟩
    iframe Henv Habs Hpool Hsb
  cases hia : h.insideAbs with
  | false =>
    obtain ⟨id, v_r, v_r', hroot, hget, hvl, hvu, _⟩ := id_lookup_update_of_insideAbs_false hia hlook hupd
    have hv_nbot : v.isBot = Bool.false := by cases v <;> simp [Val.isPlainVal] at hplain <;> rfl
    have hnbot_r : v_r.isBot = Bool.false := by
      cases v_r with
      | bot _ =>
        rcases Hole.ValHole.cases_head (holeToValHole h) with h0 | ⟨δ₀, _, h0⟩
        · rw [h0] at hvl; cases hvl; exact hv_nbot
        · rw [h0, Val.lookup_prepend] at hvl; cases δ₀ <;> cases hvl
      | _ => rfl
    have hex_pure : OwnStateNestedBaseFrameAt (GF := GF) γt M bMap qTargets L_ext S_ext ctx Ω_l ρ' S_sym_ext ⊢
        OwnStateNestedBaseFrameAt γt M bMap qTargets L_ext S_ext ctx Ω_l ρ' S_sym_ext ∗
        ⌜∃ id hv_root, h.root = .id id ∧ ρ.vars.lookup? (identKey id) = some hv_root ∧
          dataValLookup? hv_root (holeToValHole h) = some hv⌝ := by
      refine (BI.and_intro .rfl ?_).trans BI.persistent_and_sep_mp
      iintro Hfr
      icases OwnStateNestedBaseFrameAt.destr $$ Hfr with
        ⟨%L, %S, %S_sym, %uMap, %fracsEnv, %loanFracsEnv, %fracsReq, %fracsOut,
          %f_pool, %ls_pool, %edges, %hExt, %hp, Henv, Habs, Hpool, Hsb⟩
      icases (BI.BigSepM.bigSepM_delete (M := StateF) hget).1 $$ Henv with ⟨Hid, _⟩
      icases (OwnIdEntry_equiv id v_r).mp $$ Hid with ⟨%v_llbc, %hv_r, %⟨_, _, hρ_r⟩, _, Hvf⟩
      icases OwnValLoanFrac.valMatchesLLBC $$ Hvf with %hm_r
      ipureintro
      have hhu_hl : ∃ hu', dataValLookup? hv_r (holeToValHole h) = some hu' ∧ hu' = hv := by
        cases hins : (holeToValHole h).insideSharedValue with
        | false =>
          obtain ⟨u_sub, hu, _, hhl, hm_u⟩ := hm_r.lookup hvl hins
          obtain ⟨hev_u, _⟩ := valMatchesLLBC_of_isPlainVal_lift (Ω := Ω_l) hplain hm_u
          exact ⟨hu, hhl, Option.some.inj (EvalValData.det hev_u hev_ρ')⟩
        | true =>
          obtain ⟨u_sub, hu, _, hhl, hm_u⟩ := hm_r.lookup_shr hvl hins
          obtain ⟨hev_u, _⟩ := valMatchesLLBCShr_of_isPlainVal_lift (Ω := Ω_l) hplain hm_u
          exact ⟨hu, hhl, Option.some.inj (EvalValData.det hev_u hev_ρ')⟩
      rcases hhu_hl with ⟨hu, hhl, rfl⟩
      have hρid := hρ_r hnbot_r
      simp only [ρ', SemEnv.setVar, DataEnv.lookup?_set, identKey_ne_sym, ↓reduceIte] at hρid
      exact ⟨id, hv_r, hroot, hρid, hhl⟩
    icases hex_pure $$ Hframe_ρ' with ⟨Hframe_ρ', %hex⟩
    rcases hex with ⟨id₀, hv_root, hroot₀, hρ_id₀, hhl₀⟩
    have hfv : f_v ρ = LeanDev.ITree.ITree.ret hv :=
      holeOrValITree_eq_ret_of_isPlain_lift hlook hplain he hev_hu
        (fun _ _ => evalHolePrevData?_of_dataValLookup_lift hia hroot₀ hρ_id₀ hhl₀)
    irevert Hwp
    rw [hfv, LeanDev.ITree.bind_ret]
    iintro Hwp
    have hstep := state_findSharedLoanVal?_of_update_no_loanShr_lift hwf.uniqueLoanShr hwf'.uniqueLoanShr
      hia hlook hupd (containsLoanShr_false_of_isPlainVal_lift hplain) (fun _ => rfl)
    have hrstep := state_nonAbs_rev_step_lift hwf.uniqueLoanShr hwf'.uniqueLoanShr
      hia hlook hupd (containsLoanShr_false_of_isPlainVal_lift hplain) (fun _ => rfl)
    have hcompat := FindSharedLoanCompatLift2.of_bi_steps (ρ := ρ'.vars)
      (containsLoanShr_false_of_isPlainVal_lift hplain) (fun _ => rfl)
      (fun hvl' hvu' hm => valMatchesLLBCShr_of_update_same_lift
        (fun hm' => valMatchesLLBCShr_to_sym_lift hplain hty (by simp [ρ', SemEnv.setVar, DataEnv.lookup?_set]) hev_ρ' hm')
        hvl' hvu' hm) hstep hrstep
    have hwf_l' : NestedReorgBaseWF Ω_l ρ' :=
      hwf.congr_env_sym_lift (fun σ₀ hnf => hρ_old σ₀ (fun heq => hnf (heq ▸ hfresh)))
    imod (stateRel_nonAbs_val_congr_nested_sound hwf_l' hlook hupd hwf'
      (fun hia' => False.elim (by rw [hia] at hia'; cases hia'))
      (valHasNoBorrowMutAndLoans_of_isPlainVal_lift hplain).symm
      hv_nbot.symm hpl_bm.symm hpl_lm.symm
      (fun ℓ => (hpl_br ℓ).symm)
      (fun ℓ => by
        simp [Val.containsTopBorrowShrRes,
          Val.containsTopBorrowShrRes_false_of_containsBorrowShrRes_false (hpl_br ℓ)])
      (fun ℓ => (containsLoanShr_false_of_isPlainVal_lift hplain ℓ).symm)
      (fun ℓ => (containsLoanMut_false_of_isPlainVal_lift hplain ℓ).symm)
      (fun ℓ => (containsLoan_false_of_isPlainVal_lift hplain ℓ).symm)
      (by rw [hsb_v_nil]; exact .nil)
      (fun σ₀ ⟨B, hB, τ₀, R, hp₀⟩ _ => by
        have hne : σ₀ ≠ σ := fun heq => by subst heq; exact hfresh (state_containsSym_of_projBorrows_lift hB hp₀)
        simp [Val.containsSym, hne])
      hcompat
      (fun hagree' => agree_of_step_toSymbolic_lift hfresh hplain hev_hu hstep
        (hagree'.congr_env fun σ' hnf => hρ_old σ' (fun heq => hnf (heq ▸ hfresh))))
      (fun {L S S_sym fb fl u_llbc hu} => by
        iintro Hv
        icases OwnValLoanFrac.valMatchesLLBC $$ Hv with %hm_u
        have hev_u := (valMatchesLLBC_of_isPlainVal_lift (Ω := Ω_l) hplain hm_u).1
        have hhu : hu = hv := Option.some.inj (EvalValData.det hev_u hev_ρ')
        subst hhu
        icases (OwnValLoanFrac.ownPlainValTy_of_hasPlainTy (hty ▸ hasPlainTy_of_isPlainVal hplain)) $$ Hv with
          %⟨hp_ty, rfl, rfl⟩
        iapply (OwnValLoanFrac.of_sym (by simp [ρ', SemEnv.setVar, DataEnv.lookup?_set]) hp_ty))
      (fun {L S S_sym q a fb fl u_llbc hu} => by
        iintro Hs
        icases OwnShrPayload.valMatchesLLBC $$ Hs with %hm_u
        have hev_u := (valMatchesLLBCShr_of_isPlainVal_lift (Ω := Ω_l) hplain hm_u).1
        have hhu : hu = hv := Option.some.inj (EvalValData.det hev_u hev_ρ')
        subst hhu
        icases (ownShrPayload_plain_cells (hty ▸ hasPlainTy_of_isPlainVal hplain)) $$ Hs with
          ⟨%⟨hp_ty, rfl, rfl⟩, Hc⟩
        dsimp only [OwnShrPayload]; iframe Hc
        ipureintro; exact ⟨by simp [ρ', SemEnv.setVar, DataEnv.lookup?_set], hp_ty, hp_ty.sizeof_eq, rfl, rfl⟩)
      (fun _ hidx hvl' hvu' =>
        NestedShrTriple.set_of_le hidx (ShrSkelLe.of_update hvl' hvu'
          (ShrSkelLe.of_noLoanShr rfl)))) $$ Hframe_ρ' with ⟨_, Hout⟩
    imodintro; iexists ρ'
    isplitl []; · ipureintro; exact hwf'
    · iframe Hout Hwp
  | true =>
    obtain ⟨absId, idx, A, v_r, v_r', _, hfind, hidx, _, hvl, hvu, rfl⟩ :=
      abs_lookup_update_of_insideAbs_true hia hlook hupd
    have hAid : A.absId = absId := by simpa [State.findAbs?] using List.find?_some hfind
    rw [← hAid] at hfind hwf' hupd ⊢
    have hlm := val_activeLoanMutTys_of_update_lift hvl hvu (by simp [activeLoanMutTys, hpl_lm])
    have hbm := val_activeBorrowMutTys_of_update_same_ty_lift hvl hvu hty.symm (by simp [activeBorrowMutTys, hpl_bm])
    have hbr : ∀ ℓ, v_r'.containsBorrowShrRes ℓ = v_r.containsBorrowShrRes ℓ := fun ℓ =>
      val_containsBorrowShrRes_of_update hvl hvu (by simp [Val.containsBorrowShrRes, hpl_br ℓ])
    have hls : ∀ ℓ, v_r'.containsLoanShr ℓ = v_r.containsLoanShr ℓ := fun ℓ =>
      val_containsLoanShr_of_update_lift hvl hvu (by simp [Val.containsLoanShr, containsLoanShr_false_of_isPlainVal_lift hplain ℓ])
    have hlm_b : ∀ ℓ, v_r'.containsLoanMut ℓ = v_r.containsLoanMut ℓ := fun ℓ =>
      val_containsLoanMut_of_update_lift hvl hvu (by
        simp [Val.containsLoanMut, containsLoanMut_false_of_isPlainVal_lift hplain ℓ])
    have hl_b : ∀ ℓ, v_r'.containsLoan ℓ = v_r.containsLoan ℓ := fun ℓ =>
      val_containsLoan_of_update_lift hvl hvu (by
        simp [Val.containsLoan, containsLoan_false_of_isPlainVal_lift hplain ℓ])
    have hstep := state_abs_findSharedLoanVal?_of_update_no_loanShr_lift hwf.wf.allUniqueAbs
      hwf.uniqueLoanShr hwf'.uniqueLoanShr hfind hidx hvl hvu
      (containsLoanShr_false_of_isPlainVal_lift hplain) (fun _ => rfl)
    have hrstep := state_abs_rev_step_lift hwf.wf.allUniqueAbs hwf.uniqueLoanShr hwf'.uniqueLoanShr
      hfind hidx hvl hvu (containsLoanShr_false_of_isPlainVal_lift hplain) (fun _ => rfl)
    have hfv : f_v ρ = LeanDev.ITree.ITree.ret hv :=
      holeOrValITree_eq_ret_of_isPlain_lift hlook hplain he hev_hu
        (fun _ hna => False.elim (by rw [hia] at hna; cases hna))
    irevert Hwp
    rw [hfv, LeanDev.ITree.bind_ret]
    iintro Hwp
    have hcl_eq : ∀ ℓ, ({ A with vals := A.vals.set idx v_r' } : RegionAbs).containsLoan ℓ = A.containsLoan ℓ := fun ℓ => by
      simp only [RegionAbs.containsLoan, RegionAbs.containsValsLoan]
      congr 1; exact list_set_any_eq _ hidx (hl_b ℓ)
    icases (stateRel_updateAbsVals_agree_nested_lift hfind hwf'
      (list_set_flatMap_eq _ hidx hlm) (list_set_flatMap_eq _ hidx hbm)
      (fun ℓ => list_set_any_eq _ hidx (hbr ℓ))
      (fun ℓ => list_set_any_eq _ hidx (val_containsTopBorrowShrRes_of_update_lift hvl hvu (by
        simp [Val.containsTopBorrowShrRes,
          Val.containsTopBorrowShrRes_false_of_containsBorrowShrRes_false (hpl_br ℓ)])))
      (fun ℓ => list_set_any_eq _ hidx (hls ℓ))
      (fun ℓ => by simp only [RegionAbs.containsLoanMut]; exact list_set_any_eq _ hidx (hlm_b ℓ))
      hcl_eq
      (FindSharedLoanCompatLift2.of_bi_steps (containsLoanShr_false_of_isPlainVal_lift hplain) (fun _ => rfl)
        (fun hvl' hvu' hm => valMatchesLLBCShr_of_update_same_lift
          (fun hm' => valMatchesLLBCShr_to_sym_lift hplain hty (by simp [SemEnv.setVar, DataEnv.lookup?_set]) hev_ρ' hm')
          hvl' hvu' hm) hstep hrstep)
      (fun hagree' => agree_of_step_toSymbolic_lift hfresh hplain hev_hu hstep
        (hagree'.congr_env fun σ' hnf => hρ_old σ' (fun he => hnf (he ▸ hfresh))))
      (NestedShrTriple.set_of_le hidx (ShrSkelLe.of_update hvl hvu
        (ShrSkelLe.of_noLoanShr rfl)))
      (list_set_flatMap_perm valAllSymBs hidx (valAllSymBs_perm_of_update_lift hvl hvu (by rw [hsb_v_nil]; rfl)))
      (fun σ₀ ⟨B, hB, τ₀, R, hp₀⟩ hnv hc => by
        rcases EnvStateITree.containsValsSym_of_update hupd hc with hwc | hΩc
        · have hne : σ₀ ≠ σ := fun he => by subst he; exact hfresh (state_containsSym_of_projBorrows_lift hB hp₀)
          simp [Val.containsSym, hne] at hwc
        · exact hnv hΩc)) $$ Hframe_ρ' with ⟨_, Hout⟩
    imodintro; iexists ρ'
    isplitl []; · ipureintro; exact hwf'
    · iframe Hout Hwp

end NestedSection2

/-! ### Group A Part 2: Env & Borrowing / Loan Rules -/

private theorem holeToValHole_insideBorrowedValue_false_lift {h : Hole}
    (hnb : h.insideBorrowedValue = Bool.false) :
    (holeToValHole h).insideBorrowedValue = Bool.false := by
  induction h with
  | id _ => rfl
  | abs _ _ => rfl
  | step h δ ih => cases δ <;> simp_all [Hole.insideBorrowedValue, holeToValHole, ValHole.insideBorrowedValue]

private theorem toLLBCValHole_insideBorrowedValue_false_lift {h : Hole}
    (hnb : h.insideBorrowedValue = Bool.false) :
    (toLLBCValHole (holeToValHole h)).insideSharedValue = Bool.false := by
  induction h with
  | id _ | abs _ _ => rfl
  | step h δ ih =>
    simp only [Hole.insideBorrowedValue, Bool.or_eq_false_iff] at hnb
    cases δ <;> simp [ValStep.isBorrowed] at hnb <;>
      simpa [holeToValHole, toLLBCValHole, LLBC.ValHole.insideSharedValue, toLLBCValStep, LLBC.ValStep.isShared] using ih hnb

private theorem holeToValHole_insideSharedValue_false_lift {h : Hole}
    (hnb : h.insideBorrowedValue = Bool.false) :
    (holeToValHole h).insideSharedValue = Bool.false := by
  induction h with
  | id _ | abs _ _ => rfl
  | step h δ ih =>
    simp only [Hole.insideBorrowedValue, Bool.or_eq_false_iff] at hnb
    cases δ <;> simp [ValStep.isBorrowed] at hnb <;>
      simpa [holeToValHole, ValHole.insideSharedValue, ValStep.isShared] using ih hnb

private theorem insideSharedValue_prepend_lift (δ : ValStep) (vh : ValHole) :
    (Hole.ValHole.prepend δ vh).insideSharedValue = (δ.isShared || vh.insideSharedValue) := by
  induction vh with
  | here => simp [Hole.ValHole.prepend, ValHole.insideSharedValue]
  | step vh δ' ih =>
    simp only [Hole.ValHole.prepend, ValHole.insideSharedValue, ih]
    cases δ.isShared <;> cases δ'.isShared <;> simp

private theorem holeToValHole_insideSharedValue_of_insideShared_lift {h : Hole}
    (hns : h.insideSharedValue = Bool.false) :
    (holeToValHole h).insideSharedValue = Bool.false := by
  rw [holeToValHole_insideSharedValue]; exact hns

private theorem toLLBCValHole_insideSharedValue_of_insideShared_lift {h : Hole}
    (hns : h.insideSharedValue = Bool.false) :
    (toLLBCValHole (holeToValHole h)).insideSharedValue = Bool.false := by
  rw [toLLBCValHole_insideSharedValue, holeToValHole_insideSharedValue]; exact hns

private theorem val_countLoanShr_eq_of_update_eq_lift {ℓ' : Loan} :
    ∀ {vh : ValHole} {v u w v' : Val},
      v.lookup vh = some u → v.update vh w = some v' →
      w.countLoanShr ℓ' = u.countLoanShr ℓ' →
      v'.countLoanShr ℓ' = v.countLoanShr ℓ'
  | .here, _, _, _, _, hl, hu, h => by cases hl; cases hu; exact h
  | .step vh δ, v, u, w, v', hl, hu, h => by
    cases δ <;> simp only [Val.lookup] at hl <;> simp only [Val.update] at hu
    all_goals
      cases hm : v.lookup vh with
      | none => rw [hm] at hl; cases hl
      | some p =>
        rw [hm] at hl hu; cases p <;> try cases hl
        all_goals exact val_countLoanShr_eq_of_update_eq_lift hm hu (by simp [Val.countLoanShr, h])

private theorem valHasNoBorrowMutAndLoans_lookup_false_lift :
    ∀ {vh : ValHole} {v u : LLBCSharp.Val},
      v.lookup vh = some u → valHasNoBorrowMutAndLoans u = Bool.false →
      valHasNoBorrowMutAndLoans v = Bool.false
  | .here, _, _, hl, hno => by cases hl; exact hno
  | .step vh δ, v, u, hl, hno => by
    cases δ <;> simp only [Val.lookup] at hl
    all_goals
      cases hm : v.lookup vh with
      | none => rw [hm] at hl; cases hl
      | some p =>
        rw [hm] at hl; cases p <;> try cases hl
        refine valHasNoBorrowMutAndLoans_lookup_false_lift hm ?_
        all_goals try exact hno
        all_goals try rfl
        all_goals simp [valHasNoBorrowMutAndLoans, hno]

private theorem valAllSymBs_split_of_update_lift {v_r u w v_r' : Val} {vh : ValHole}
    (hl : v_r.lookup vh = some u) (hu : v_r.update vh w = some v_r')
    (hw : valAllSymBs w = []) :
    (valAllSymBs v_r' ++ valAllSymBs u).Perm (valAllSymBs v_r) := by
  induction v_r generalizing vh v_r' with
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | symB _ _ | ignored _ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, _, rfl⟩
    · cases hl; cases hu; simp [hw]
    · rw [Val.lookup_prepend] at hl; cases δ₀ <;> cases hl
  | left z _ ih | right z _ ih | borrowMut _ z ih | loanShr _ z ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · cases hl; cases hu; simp [hw]
    · rw [Val.lookup_prepend] at hl; rw [Val.update_prepend] at hu
      cases δ₀ <;> simp only [Val.lookup, Option.map_eq_some_iff] at hl hu <;> try contradiction
      all_goals rcases hu with ⟨z', hup, rfl⟩; simpa [valAllSymBs] using ih hl hup
  | pair z₀ z₁ ih₀ ih₁ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · cases hl; cases hu; simp [hw]
    · rw [Val.lookup_prepend] at hl; rw [Val.update_prepend] at hu
      cases δ₀ <;> simp only [Val.lookup, Option.map_eq_some_iff] at hl hu <;> try contradiction
      · rcases hu with ⟨z₀', hup, rfl⟩
        simp only [valAllSymBs, List.append_assoc]
        exact ((List.perm_append_comm).append_left _).trans (by
          rw [← List.append_assoc]; exact (ih₀ hl hup).append_right _)
      · rcases hu with ⟨z₁', hup, rfl⟩
        simpa [valAllSymBs, List.append_assoc] using (ih₁ hl hup).append_left _

private theorem stateValSymBs_set_perm_lift {Ω_l : State} {id_r : Ident} {v_r v_r' : Val}
    (hget : Ω_l id_r = some v_r) (hp : (valAllSymBs v_r').Perm (valAllSymBs v_r)) :
    (stateValSymBs (Ω_l.set id_r v_r')).Perm (stateValSymBs Ω_l) := by
  have h1 : (stateEnvSymBs (Ω_l.set id_r v_r').env).Perm
      (valAllSymBs v_r' ++ stateEnvSymBs (Iris.Std.PartialMap.delete (M := LLBCSharp.StateF) Ω_l.env id_r)) :=
    stateEnvSymBs_insert_delete
  have h2 : (stateEnvSymBs Ω_l.env).Perm
      (valAllSymBs v_r ++ stateEnvSymBs (Iris.Std.PartialMap.delete (M := LLBCSharp.StateF) Ω_l.env id_r)) :=
    stateEnvSymBs_delete hget
  exact ((h1.trans (hp.append_right _)).trans h2.symm).append_right _

private theorem foldEnvFrac_move_lift {Ω_l : State} {id_r : Ident} {v_r v_r' w_anon : Val} {u : Unnamed}
    (fracs : Ident → FracMap) (f_u f_ctx : FracMap)
    (hget : Ω_l id_r = some v_r) (hf_id : fracs id_r = FracMap.add f_u f_ctx)
    (hfresh : (Ω_l.set id_r v_r') (.unnamed u) = none) (hne_u : id_r ≠ .unnamed u) :
    let fracs' : Ident → FracMap := fun id' =>
      if id' == .unnamed u then f_u else if id' == id_r then f_ctx else fracs id'
    foldEnvFrac ((Ω_l.set id_r v_r').set (.unnamed u) w_anon).env fracs' = foldEnvFrac Ω_l.env fracs := by
  intro fracs'
  dsimp only [State.set]
  have h1 := foldEnvFrac_insert (env := Iris.Std.PartialMap.insert (M := StateF) Ω_l.env id_r v_r')
    fracs' hfresh (v := w_anon)
  have h2 := foldEnvFrac_set_of_some (env := Ω_l.env) fracs' f_ctx (w := v_r') hget
  have heq_f : fracs' id_r = f_ctx := by simp [fracs', hne_u]
  have heq_u : fracs' (.unnamed u) = f_u := by simp [fracs']
  rw [heq_u] at h1
  have hmap_congr : (fun id' => if (id' == id_r) = Bool.true then f_ctx else fracs' id') = fracs' :=
    funext fun id' => by by_cases he : id' = id_r <;> simp [he, heq_f]
  rw [hmap_congr] at h2
  have hdel_congr : foldEnvFrac (Iris.Std.PartialMap.delete (M := StateF) Ω_l.env id_r) fracs' =
      foldEnvFrac (Iris.Std.PartialMap.delete (M := StateF) Ω_l.env id_r) fracs := by
    refine foldEnvFrac_congr fun id' w' hgd => ?_
    rw [Iris.Std.LawfulPartialMap.get?_delete (M := StateF)] at hgd
    split at hgd
    · cases hgd
    · rename_i hne_id
      have hne_id' : id' ≠ id_r := Ne.symm hne_id
      have hne_un : id' ≠ .unnamed u := fun he => by
        subst he
        have h0 : Ω_l (.unnamed u) = none := by simpa [State.set_ne _ _ hne_u.symm] using hfresh
        change Ω_l (.unnamed u) = some w' at hgd
        rw [h0] at hgd; cases hgd
      simp [fracs', hne_un, hne_id']
  rw [h1, h2, hdel_congr, ← FracMap.add_assoc, ← hf_id, ← foldEnvFrac_delete fracs hget]

private theorem holeHasLLBCAddr_spec_lift {uMap : Unnamed → Option LLBC.Unnamed}
    {bMap : Var → Option PL.BlockId} {h : Hole} {id : Ident} {v_r u : Val}
    (ha : holeHasLLBCAddr h = Bool.true) (hroot : h.root = .id id)
    (hvl : v_r.lookup (holeToValHole h) = some u)
    (hvar : match id with | .var _ => (idRtLoc? uMap bMap id).isSome = Bool.true | .unnamed _ => True)
    (hno : idRtLoc? uMap bMap id = none → valHasNoBorrowMutAndLoans v_r = Bool.true) :
    ∃ loc, idRtLoc? uMap bMap id = some loc ∧
      llbcHoleHasAddr loc (toLLBCValHole (holeToValHole h)) = Bool.true := by
  have hna := Hole.insideAbs_false_of_hasLLBCAddr ha
  suffices hh : ∀ h' : Hole, holeHasLLBCAddr h' = Bool.true → h'.insideAbs = Bool.false →
      h'.root = .id id → ∀ w, v_r.lookup (holeToValHole h') = some w →
      ∃ loc, idRtLoc? uMap bMap id = some loc ∧
        llbcHoleHasAddr loc (toLLBCValHole (holeToValHole h')) = Bool.true from
    hh h ha hna hroot u hvl
  intro h' ha' hna' hr' w hlw
  induction h' generalizing w with
  | id id' =>
    dsimp only [Hole.root] at hr'; cases hr'
    cases id with
    | var x =>
      cases hl : idRtLoc? uMap bMap (.var x) with
      | none => simp [hl] at hvar
      | some loc =>
        refine ⟨loc, rfl, ?_⟩
        dsimp only [idRtLoc?] at hl
        cases hb : bMap x with
        | none => simp [hb] at hl
        | some bi => simp [hb] at hl; subst hl; rfl
    | unnamed _ => simp [holeHasLLBCAddr, Hole.hasLLBCAddr] at ha'
  | abs _ _ => cases ha'
  | step h'' δ ih =>
    cases hm : v_r.lookup (holeToValHole h'') with
    | none => cases δ <;> simp [holeToValHole, Val.lookup, hm] at hlw
    | some p =>
      cases δ with
      | borrowMut =>
        cases hl : idRtLoc? uMap bMap id with
        | some loc => exact ⟨loc, rfl, rfl⟩
        | none =>
          exfalso
          have hno' := hno hl
          simp only [holeToValHole, Val.lookup] at hlw; rw [hm] at hlw
          cases p <;> cases hlw
          exact absurd (valHasNoBorrowMutAndLoans_lookup_false_lift hm rfl) (by simp [hno'])
      | fst | snd | left | right | loanShr =>
        dsimp only [holeHasLLBCAddr, Hole.hasLLBCAddr] at ha'
        dsimp only [Hole.insideAbs] at hna'
        dsimp only [Hole.root] at hr'
        obtain ⟨loc, hl, haddr'⟩ := ih ha' hna' hr' p hm
        exact ⟨loc, hl, by simpa [holeToValHole, toLLBCValHole, llbcHoleHasAddr, toLLBCValStep] using haddr'⟩

private theorem val_move_noShr_findSharedLoan?_lift {v_r v_r' u w_zero : Val} {vh : ValHole}
    {ℓ' : Loan} {w : Val}
    (hvl : v_r.lookup vh = some u) (hvu : v_r.update vh w_zero = some v_r')
    (hns : vh.insideSharedValue = Bool.false) (hc : v_r.countLoanShr ℓ' ≤ 1)
    (hwz : ∀ ℓ₀, w_zero.containsLoanShr ℓ₀ = Bool.false) :
    v_r.findSharedLoan? ℓ' = some w ↔ v_r'.findSharedLoan? ℓ' = some w ∨ u.findSharedLoan? ℓ' = some w := by
  have hwz_none : w_zero.findSharedLoan? ℓ' = none := findSharedLoan?_eq_none_of_contains_false_lift (hwz ℓ')
  induction v_r generalizing vh v_r' with
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | symB _ _ | ignored _ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, _, rfl⟩
    · cases hvl; cases hvu; simp [Val.findSharedLoan?, hwz_none]
    · rw [Val.lookup_prepend] at hvl; cases δ₀ <;> cases hvl
  | loanShr _ z _ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · cases hvl; cases hvu; simp [hwz_none]
    · rw [Val.lookup_prepend] at hvl; rw [insideSharedValue_prepend_lift] at hns
      cases δ₀ <;> simp [ValStep.isShared, Val.lookup] at hns hvl
  | left z _ ih | right z _ ih | borrowMut _ z ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · cases hvl; cases hvu; simp [Val.findSharedLoan?, hwz_none]
    · rw [Val.lookup_prepend] at hvl; rw [Val.update_prepend] at hvu; rw [insideSharedValue_prepend_lift] at hns
      cases δ₀ <;> simp only [Val.lookup, Option.map_eq_some_iff] at hvl hvu <;> try contradiction
      rcases hvu with ⟨z', hup, rfl⟩
      exact ih (v_r' := z') hvl hup (by simpa [ValStep.isShared] using hns) hc
  | pair z₀ z₁ ih₀ ih₁ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · cases hvl; cases hvu; simp [Val.findSharedLoan?, hwz_none]
    · rw [Val.lookup_prepend] at hvl; rw [Val.update_prepend] at hvu; rw [insideSharedValue_prepend_lift] at hns
      simp only [Val.countLoanShr] at hc
      have hns' : vh'.insideSharedValue = Bool.false := by cases δ₀ <;> simp_all [ValStep.isShared]
      have hz₀_none : z₀.countLoanShr ℓ' = 0 → z₀.findSharedLoan? ℓ' = none := Val.findSharedLoan?_eq_none_iff.mpr
      have hz₁_none : z₁.countLoanShr ℓ' = 0 → z₁.findSharedLoan? ℓ' = none := Val.findSharedLoan?_eq_none_iff.mpr
      cases δ₀ <;> simp only [Val.lookup, Option.map_eq_some_iff] at hvl hvu <;> try contradiction
      · rcases hvu with ⟨z₀', hup, rfl⟩
        by_cases h0 : z₀.countLoanShr ℓ' = 0
        · have hf0 := hz₀_none h0
          have hc0 : z₀.containsLoanShr ℓ' = Bool.false := Bool.eq_false_iff.mpr fun h => by
            obtain ⟨w₀, hw₀⟩ := val_exists_findSharedLoan?_of_containsLoanShr_lift z₀ h
            rw [hw₀] at hf0; cases hf0
          have hcu : u.containsLoanShr ℓ' = Bool.false := Bool.eq_false_iff.mpr fun h => by
            rw [val_containsLoanShr_of_lookup_lift hvl h] at hc0; cases hc0
          have hc0' : z₀'.containsLoanShr ℓ' = Bool.false := Bool.eq_false_iff.mpr fun h => by
            rcases containsLoanShr_of_val_update hup h with h' | h'
            · rw [h'] at hc0; cases hc0
            · rw [hwz ℓ'] at h'; cases h'
          simp [Val.findSharedLoan?, hf0, findSharedLoan?_eq_none_of_contains_false_lift hc0',
            findSharedLoan?_eq_none_of_contains_false_lift hcu]
        · have h1 : z₁.countLoanShr ℓ' = 0 := by omega
          simp [Val.findSharedLoan?, hz₁_none h1, ih₀ hvl hup hns' (by omega)]
      · rcases hvu with ⟨z₁', hup, rfl⟩
        by_cases h0 : z₀.countLoanShr ℓ' = 0
        · simp [Val.findSharedLoan?, hz₀_none h0, ih₁ hvl hup hns' (by omega)]
        · have h1 : z₁.countLoanShr ℓ' = 0 := by omega
          have hf1 := hz₁_none h1
          have hc1 : z₁.containsLoanShr ℓ' = Bool.false := Bool.eq_false_iff.mpr fun h => by
            obtain ⟨w₁, hw₁⟩ := val_exists_findSharedLoan?_of_containsLoanShr_lift z₁ h
            rw [hw₁] at hf1; cases hf1
          have hcu : u.containsLoanShr ℓ' = Bool.false := Bool.eq_false_iff.mpr fun h => by
            rw [val_containsLoanShr_of_lookup_lift hvl h] at hc1; cases hc1
          have hc1' : z₁'.containsLoanShr ℓ' = Bool.false := Bool.eq_false_iff.mpr fun h => by
            rcases containsLoanShr_of_val_update hup h with h' | h'
            · rw [h'] at hc1; cases hc1
            · rw [hwz ℓ'] at h'; cases h'
          have hf0 : ∃ w₀, z₀.findSharedLoan? ℓ' = some w₀ := by
            cases hf0' : z₀.findSharedLoan? ℓ' with
            | none => rw [Val.findSharedLoan?_eq_none_iff] at hf0'; exact False.elim (h0 hf0')
            | some w₀ => exact ⟨w₀, rfl⟩
          rcases hf0 with ⟨w₀, hw₀⟩
          simp [Val.findSharedLoan?, hw₀, findSharedLoan?_eq_none_of_contains_false_lift hc1',
            findSharedLoan?_eq_none_of_contains_false_lift hcu]

private theorem state_move_noShr_findSharedLoanVal?_lift {Ω_l : State} {id_r : Ident}
    {v_r v_r' v w_zero w_anon : Val} {vh : ValHole} {u : Unnamed}
    (hu : Ω_l.UniqueLoanShr) (hu' : ((Ω_l.set id_r v_r').set (.unnamed u) w_anon).UniqueLoanShr)
    (hget : Ω_l id_r = some v_r) (hvl : v_r.lookup vh = some v) (hvu : v_r.update vh w_zero = some v_r')
    (hns : vh.insideSharedValue = Bool.false) (hfresh : (Ω_l.set id_r v_r') (.unnamed u) = none)
    (hne_u : id_r ≠ .unnamed u)
    (hwz : ∀ ℓ₀, w_zero.containsLoanShr ℓ₀ = Bool.false)
    (hwanon : ∀ ℓ₀ w, w_anon.findSharedLoan? ℓ₀ = some w ↔ v.findSharedLoan? ℓ₀ = some w) :
    ∀ ℓ', ((Ω_l.set id_r v_r').set (.unnamed u) w_anon).findSharedLoanVal? ℓ' = Ω_l.findSharedLoanVal? ℓ' := by
  intro ℓ'; apply Option.ext; intro w
  simp only [State.findSharedLoanVal?_eq_some_iff (hu' ℓ'), State.findSharedLoanVal?_eq_some_iff (hu ℓ')]
  have hv_iff := val_move_noShr_findSharedLoan?_lift hvl hvu hns ((hu ℓ').1 id_r v_r hget) hwz (w := w)
  constructor
  · rintro (⟨id₀, z₀, hg₀, hfz⟩ | ⟨A, hA, z₀, hz₀, hfz⟩)
    · simp only [State.set_apply] at hg₀; split at hg₀
      · cases hg₀; exact .inl ⟨id_r, v_r, hget, hv_iff.mpr (.inr ((hwanon ℓ' w).mp hfz))⟩
      · split at hg₀
        · cases hg₀; exact .inl ⟨id_r, v_r, hget, hv_iff.mpr (.inl hfz)⟩
        · exact .inl ⟨id₀, z₀, hg₀, hfz⟩
    · exact .inr ⟨A, hA, z₀, hz₀, hfz⟩
  · rintro (⟨id₀, z₀, hg₀, hfz⟩ | ⟨A, hA, z₀, hz₀, hfz⟩)
    · by_cases hid₀ : id₀ = id_r
      · subst hid₀; rw [hget] at hg₀; cases hg₀
        rcases hv_iff.mp hfz with h1 | h2
        · exact .inl ⟨id₀, v_r', by rw [State.set_ne _ _ hne_u, State.set_self], h1⟩
        · exact .inl ⟨.unnamed u, w_anon, State.set_self _ _ _, (hwanon ℓ' w).mpr h2⟩
      · refine .inl ⟨id₀, z₀, ?_, hfz⟩
        have hnu : id₀ ≠ .unnamed u := by
          rintro rfl; have hg1 : (Ω_l.set id_r v_r') (.unnamed u) = some z₀ := by
            rw [State.set_ne _ _ (Ne.symm hne_u)]; exact hg₀
          rw [hfresh] at hg1; cases hg1
        rw [State.set_ne _ _ hnu, State.set_ne _ _ hid₀]; exact hg₀
    · exact .inr ⟨A, hA, z₀, hz₀, hfz⟩

private theorem evalVal_stripLoans_bot_or_loanMut_false_lift {Ω : State} {ρ : DataEnv} {v : Val}
    {τ : Ty} {hv : DataVal} (hst : v.stripLoans = .bot τ ∨ ∃ ℓ, v.stripLoans = .loanMut ℓ τ)
    (hev : EvalValData Ω ρ v (some hv)) : False := by
  induction v generalizing τ with
  | loanShr ℓ v ih => cases hev with | loanShr _ h => exact ih hst h
  | bot _ | loanMut _ _ => cases hev
  | _ => rcases hst with h | ⟨_, h⟩ <;> cases h

private theorem holeToITreeState_none_strip_lift {Eff : LeanDev.ITree.Effect} {Ω : State} {h : Hole} {v : Val}
    (hna : h.insideAbs = Bool.false) (hlook : Ω.lookup h = some v)
    (hnone : holeToITreeState (E := Eff) Ω h = none) :
    ∃ τ₀, v.stripLoans = .bot τ₀ ∨ ∃ ℓ₀, v.stripLoans = .loanMut ℓ₀ τ₀ := by
  obtain ⟨e₀, he₀⟩ := evalHoleITree_ne_none (E := Eff) (h := h) hna
  dsimp only [holeToITreeState] at hnone
  rw [hlook, Option.map_some] at hnone
  cases hs : v.stripLoans with
  | bot τ₀ => exact ⟨τ₀, .inl rfl⟩
  | loanMut ℓ₀ τ₀ => exact ⟨τ₀, .inr ⟨ℓ₀, rfl⟩⟩
  | sym _ _ => simp [hs] at hnone
  | borrowMut _ w => cases w <;> simp [hs, he₀] at hnone
  | _ => simp [hs, he₀] at hnone

private theorem val_findSharedLoan?_of_lookup_notShr_lift {v_r : Val} {vh : ValHole} {ℓ₀ : Loan} {z : Val}
    (hvl : v_r.lookup vh = some (.loanShr ℓ₀ z)) (hns : vh.insideSharedValue = Bool.false)
    (hc : v_r.countLoanShr ℓ₀ ≤ 1) :
    v_r.findSharedLoan? ℓ₀ = some z := by
  induction v_r generalizing vh with
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | symB _ _ | ignored _ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, _, rfl⟩
    · cases hvl
    · rw [Val.lookup_prepend] at hvl; cases δ₀ <;> cases hvl
  | left z₀ _ ih | right z₀ _ ih | borrowMut _ z₀ ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · cases hvl
    · rw [Val.lookup_prepend] at hvl; rw [insideSharedValue_prepend_lift] at hns
      cases δ₀ <;> simp only [Val.lookup] at hvl <;> try contradiction
      exact ih hvl (by simpa [ValStep.isShared] using hns) hc
  | loanShr _ _ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · cases hvl; simp [Val.findSharedLoan?]
    · rw [Val.lookup_prepend] at hvl; rw [insideSharedValue_prepend_lift] at hns
      cases δ₀ <;> simp [ValStep.isShared, Val.lookup] at hns hvl
  | pair z₀ z₁ ih₀ ih₁ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · cases hvl
    · rw [Val.lookup_prepend] at hvl; rw [insideSharedValue_prepend_lift] at hns
      simp only [Val.countLoanShr] at hc
      have hns' : vh'.insideSharedValue = Bool.false := by cases δ₀ <;> simp_all [ValStep.isShared]
      cases δ₀ <;> simp only [Val.lookup] at hvl <;> try contradiction
      · simp [Val.findSharedLoan?, ih₀ hvl hns' (by omega)]
      · have hc1 : 1 ≤ z₁.countLoanShr ℓ₀ :=
          Val.containsLoanShr_iff_countLoanShr_pos.mp (val_containsLoanShr_of_lookup_lift hvl (by simp [Val.containsLoanShr]))
        have hz₀ : z₀.countLoanShr ℓ₀ = 0 := by omega
        simp [Val.findSharedLoan?, Val.findSharedLoan?_eq_none_iff.mpr hz₀, ih₁ hvl hns' (by omega)]

private theorem not_loanShr_of_strip_bot_or_loanMut_agree_lift {Ω_l : State} {ρ : DataEnv}
    {S : ShrCtx} {qTargets f_total : FracMap} {id_r : Ident} {v_r v : Val} {vh : ValHole} {τ₀ : Ty}
    (hu : Ω_l.UniqueLoanShr) (hget : Ω_l id_r = some v_r) (hvl : v_r.lookup vh = some v)
    (hns : vh.insideSharedValue = Bool.false)
    (hshr : ∀ ℓ, (∃ id w, Ω_l id = some w ∧ w.containsLoanShr ℓ = Bool.true) → (f_total ℓ).isSome = Bool.true)
    (hqt : ∀ ℓ q, qTargets ℓ = some q → ¬ Ω_l.containsLoanShr ℓ)
    (hS : ∀ ℓ, (f_total ℓ).isSome = Bool.true → (S ℓ).isSome = Bool.true)
    (hagree : ShrCtxLocalEvalAgree qTargets Ω_l ρ S)
    (hst : v.stripLoans = .bot τ₀ ∨ ∃ ℓ₀, v.stripLoans = .loanMut ℓ₀ τ₀) :
    v = .bot τ₀ ∨ ∃ ℓ₀, v = .loanMut ℓ₀ τ₀ := by
  cases v with
  | bot τ' => rcases hst with h | ⟨_, h⟩ <;> cases h; exact .inl rfl
  | loanMut ℓ₀ τ' => rcases hst with h | ⟨_, h⟩ <;> cases h; exact .inr ⟨ℓ₀, rfl⟩
  | loanShr ℓ₁ z =>
    exfalso
    have hcs_r : v_r.containsLoanShr ℓ₁ = Bool.true :=
      val_containsLoanShr_of_lookup_lift hvl (by simp [Val.containsLoanShr])
    have hs1 := hS ℓ₁ (hshr ℓ₁ ⟨id_r, v_r, hget, hcs_r⟩)
    cases hs_val : S ℓ₁ with
    | none => rw [hs_val] at hs1; cases hs1
    | some p =>
      have hq_none : qTargets ℓ₁ = none := by
        cases hq : qTargets ℓ₁ with
        | none => rfl
        | some q => exact False.elim (hqt ℓ₁ q hq (.inl ⟨id_r, v_r, hget, hcs_r⟩))
      obtain ⟨w, hfw, hew⟩ := hagree ℓ₁ p.1 p.2 hq_none hs_val
      have hf_vr := val_findSharedLoan?_of_lookup_notShr_lift hvl hns ((hu ℓ₁).1 id_r v_r hget)
      have hf_st : Ω_l.findSharedLoanVal? ℓ₁ = some z :=
        (State.findSharedLoanVal?_eq_some_iff (hu ℓ₁)).mpr (.inl ⟨id_r, v_r, hget, hf_vr⟩)
      rw [hf_st] at hfw; cases hfw
      exact evalVal_stripLoans_bot_or_loanMut_false_lift hst (.loanShr ℓ₁ hew)
  | _ => rcases hst with h | ⟨_, h⟩ <;> cases h

private theorem fml_isSome_add_left_lift {a b : Option ShrFrac} (h : a.isSome = Bool.true) :
    (optQpAdd a b).isSome = Bool.true := by
  cases a <;> cases b <;> simp_all [optQpAdd]

private theorem holeToITreeState_isSome_move_lift {Eff : LeanDev.ITree.Effect}
    {Ω : State} {h : Hole} {v : Val}
    (hna : h.insideAbs = Bool.false) (hlook : Ω.lookup h = some v)
    (hno : v.hasOuterLoan = Bool.false) (hnb : v.isBot = Bool.false) :
    ∃ (k : SemEnv Eff → LeanDev.ITree.ITree (LeanDev.ITree.BaseE ⊕ₑ Eff) DataVal),
      holeToITreeState Ω h = some k := by
  have hst : v.stripLoans = v := by cases v <;> simp [Val.hasOuterLoan] at hno <;> rfl
  obtain ⟨e₀, he₀⟩ := evalHoleITree_ne_none (E := Eff) (h := h) hna
  dsimp only [holeToITreeState]
  rw [hlook, Option.map_some, hst]
  cases v with
  | bot _ => cases hnb
  | loanMut _ _ | loanShr _ _ => simp [Val.hasOuterLoan] at hno
  | borrowMut _ w =>
    cases w <;> simp [he₀]
    all_goals exact ⟨_, rfl⟩
  | _ => simp [he₀]

private def freshMutLoanContLift {Eff : LeanDev.ITree.Effect} {R : Type}
    (h : Hole) (v : Val) (τ : Ty) (u : Unnamed) (k_r : ContITree Eff R) (ρ : SemEnv Eff)
    (dv : DataVal) :
    LeanDev.ITree.ITree (LeanDev.ITree.BaseE ⊕ₑ Eff) R :=
  let ρ' := ρ.setVar (.anon u) dv
  match h with
  | .id id_root =>
    if v.isBot then k_r (ρ'.setVar (identKey id_root) (defaultDataVal τ)) else k_r ρ'
  | _ => k_r ρ'

private def freshMutLoanIsBotIdLift (h : Hole) (v : Val) : Bool :=
  match h with
  | .id _ => v.isBot
  | _ => Bool.false

private theorem valHasNoBorrowMutAndLoans_eq_of_isBot_false_lift {v : Val} (h : v.isBot = Bool.false) :
    (∃ τ₀, v = .bot τ₀) → False := fun ⟨_, heq⟩ => by subst heq; cases h

private theorem valMatchesLLBCShr_sym_lookup_of_stripLoans_lift {L : Loan → LLBC.Loan} {S : ShrCtx}
    {ρ : DataEnv} {v : Val} {u_pl : LLBC.Val} {hu : DataVal} {S_sym : SymCtx}
    (hm : ValMatchesLLBCShr L S ρ v u_pl hu S_sym) :
    (∀ σ τ, v.stripLoans = .sym σ τ → ρ.lookup? (.sym σ) = some hu) ∧
    (∀ σ τ, v.stripLoans = .symB σ τ → ρ.lookup? (.sym σ) = some hu) ∧
    (∀ ℓ σ τ, v.stripLoans = .borrowMut ℓ (.sym σ τ) → ρ.lookup? (.sym σ) = some hu) ∧
    (∀ ℓ σ τ, v.stripLoans = .borrowMut ℓ (.symB σ τ) → ρ.lookup? (.sym σ) = some hu) := by
  induction v generalizing u_pl with
  | loanShr _ v ih => exact ih hm.2
  | sym σ₀ τ₀ =>
    exact ⟨fun σ τ h => by cases h; exact hm.1, (fun _ _ h => by cases h),
      (fun _ _ _ h => by cases h), (fun _ _ _ h => by cases h)⟩
  | symB σ₀ τ₀ =>
    rcases hm with ⟨_, hρ, _⟩
    exact ⟨(fun _ _ h => by cases h), fun σ τ h => by cases h; exact hρ,
      (fun _ _ _ h => by cases h), (fun _ _ _ h => by cases h)⟩
  | borrowMut ℓ₀ w =>
    rcases hm with ⟨_, u_w, hmw⟩
    cases w with
    | sym σ₀ τ₀ =>
      exact ⟨(fun _ _ h => by cases h), (fun _ _ h => by cases h),
        fun ℓ σ τ h => by cases h; exact hmw.1, (fun _ _ _ h => by cases h)⟩
    | symB σ₀ τ₀ =>
      rcases hmw with ⟨_, hρ, _⟩
      exact ⟨(fun _ _ h => by cases h), (fun _ _ h => by cases h),
        (fun _ _ _ h => by cases h), fun ℓ σ τ h => by cases h; exact hρ⟩
    | _ => exact ⟨(fun _ _ h => by cases h), (fun _ _ h => by cases h),
      (fun _ _ _ h => by cases h), (fun _ _ _ h => by cases h)⟩
  | _ => exact ⟨(fun _ _ h => by cases h), (fun _ _ h => by cases h),
    (fun _ _ _ h => by cases h), (fun _ _ _ h => by cases h)⟩

private theorem valMatchesLLBC_sym_lookup_of_stripLoans_lift {L : Loan → LLBC.Loan} {S : ShrCtx}
    {ρ : DataEnv} {v : Val} {u_pl : LLBC.Val} {hu : DataVal} {S_sym : SymCtx}
    (hm : ValMatchesLLBCOwn L S ρ v u_pl hu S_sym) :
    (∀ σ τ, v.stripLoans = .sym σ τ → ρ.lookup? (.sym σ) = some hu) ∧
    (∀ σ τ, v.stripLoans = .symB σ τ → ρ.lookup? (.sym σ) = some hu) ∧
    (∀ ℓ σ τ, v.stripLoans = .borrowMut ℓ (.sym σ τ) → ρ.lookup? (.sym σ) = some hu) ∧
    (∀ ℓ σ τ, v.stripLoans = .borrowMut ℓ (.symB σ τ) → ρ.lookup? (.sym σ) = some hu) := by
  induction v generalizing u_pl with
  | loanShr _ v _ => simpa [Val.stripLoans] using valMatchesLLBCShr_sym_lookup_of_stripLoans_lift hm.2
  | sym σ₀ τ₀ =>
    exact ⟨fun σ τ h => by cases h; exact hm.1, (fun _ _ h => by cases h),
      (fun _ _ _ h => by cases h), (fun _ _ _ h => by cases h)⟩
  | symB σ₀ τ₀ =>
    rcases hm with ⟨_, hρ, _⟩
    exact ⟨(fun _ _ h => by cases h), fun σ τ h => by cases h; exact hρ,
      (fun _ _ _ h => by cases h), (fun _ _ _ h => by cases h)⟩
  | borrowMut ℓ₀ w =>
    rcases hm with ⟨_, _, hmw⟩
    cases w with
    | sym σ₀ τ₀ =>
      exact ⟨(fun _ _ h => by cases h), (fun _ _ h => by cases h),
        fun ℓ σ τ h => by cases h; exact hmw.1, (fun _ _ _ h => by cases h)⟩
    | symB σ₀ τ₀ =>
      rcases hmw with ⟨_, hρ, _⟩
      exact ⟨(fun _ _ h => by cases h), (fun _ _ h => by cases h),
        (fun _ _ _ h => by cases h), fun ℓ σ τ h => by cases h; exact hρ⟩
    | _ => exact ⟨(fun _ _ h => by cases h), (fun _ _ h => by cases h),
      (fun _ _ _ h => by cases h), (fun _ _ _ h => by cases h)⟩
  | _ => exact ⟨(fun _ _ h => by cases h), (fun _ _ h => by cases h),
    (fun _ _ _ h => by cases h), (fun _ _ _ h => by cases h)⟩

private theorem val_lookup_bot_eq_none_of_step_lift {vh : ValHole} {δ : ValStep} {τ : Ty} :
    (Val.bot τ).lookup (.step vh δ) = none := by
  rcases Hole.ValHole.cases_head (.step vh δ) with h0 | ⟨δ₀, _, h0⟩
  · cases vh <;> cases h0
  · rw [h0, Val.lookup_prepend]; cases δ₀ <;> rfl

private theorem val_containsBorrowShrRes_of_lookup_lift {v u : Val} {vh : ValHole} {ℓ : Loan}
    (hl : v.lookup vh = some u) (hc : u.containsBorrowShrRes ℓ = Bool.true) :
    v.containsBorrowShrRes ℓ = Bool.true := by
  induction v generalizing vh with
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | symB _ _ | ignored _ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, _, rfl⟩
    · cases hl; exact hc
    · rw [Val.lookup_prepend] at hl; cases δ₀ <;> cases hl
  | left z _ ih | right z _ ih | borrowMut _ z ih | loanShr _ z ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · cases hl; exact hc
    · rw [Val.lookup_prepend] at hl; cases δ₀ <;> simp only [Val.lookup] at hl <;> try contradiction
      exact ih hl
  | pair z₀ z₁ ih₀ ih₁ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · cases hl; exact hc
    · rw [Val.lookup_prepend] at hl; cases δ₀ <;> simp only [Val.lookup] at hl <;> try contradiction
      · simp [Val.containsBorrowShrRes, ih₀ hl]
      · simp [Val.containsBorrowShrRes, ih₁ hl]

private theorem val_containsBorrowShrRes_of_update_lift {v w v' : Val} {vh : ValHole} {ℓ : Loan}
    (hu : v.update vh w = some v') (hc : v'.containsBorrowShrRes ℓ = Bool.true) :
    v.containsBorrowShrRes ℓ = Bool.true ∨ w.containsBorrowShrRes ℓ = Bool.true := by
  induction v generalizing vh v' with
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | symB _ _ | ignored _ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, _, rfl⟩
    · cases hu; exact .inr hc
    · rw [Val.update_prepend] at hu; cases δ₀ <;> cases hu
  | left z _ ih | right z _ ih | borrowMut _ z ih | loanShr _ z ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · cases hu; exact .inr hc
    · rw [Val.update_prepend] at hu
      cases δ₀ <;> simp only [Option.map_eq_some_iff] at hu <;> try contradiction
      rcases hu with ⟨z', hup, rfl⟩
      exact (ih hup (by simpa [Val.containsBorrowShrRes] using hc)).imp (fun h => by simp [Val.containsBorrowShrRes, h]) id
  | pair z₀ z₁ ih₀ ih₁ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · cases hu; exact .inr hc
    · rw [Val.update_prepend] at hu
      cases δ₀ <;> simp only [Option.map_eq_some_iff] at hu <;> try contradiction
      · rcases hu with ⟨z₀', hup, rfl⟩
        simp only [Val.containsBorrowShrRes, Bool.or_eq_true] at hc
        rcases hc with h0 | h1
        · exact (ih₀ hup h0).imp (fun h => by simp [Val.containsBorrowShrRes, h]) id
        · exact .inl (by simp [Val.containsBorrowShrRes, h1])
      · rcases hu with ⟨z₁', hup, rfl⟩
        simp only [Val.containsBorrowShrRes, Bool.or_eq_true] at hc
        rcases hc with h0 | h1
        · exact .inl (by simp [Val.containsBorrowShrRes, h0])
        · exact (ih₁ hup h1).imp (fun h => by simp [Val.containsBorrowShrRes, h]) id

private theorem val_containsLoanMut_of_lookup_lift {v u : Val} {vh : ValHole} {ℓ : Loan}
    (hl : v.lookup vh = some u) (hc : u.containsLoanMut ℓ = Bool.true) :
    v.containsLoanMut ℓ = Bool.true := by
  induction v generalizing vh with
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | symB _ _ | ignored _ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, _, rfl⟩
    · cases hl; exact hc
    · rw [Val.lookup_prepend] at hl; cases δ₀ <;> cases hl
  | left z _ ih | right z _ ih | borrowMut _ z ih | loanShr _ z ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · cases hl; exact hc
    · rw [Val.lookup_prepend] at hl; cases δ₀ <;> simp only [Val.lookup] at hl <;> try contradiction
      exact ih hl
  | pair z₀ z₁ ih₀ ih₁ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · cases hl; exact hc
    · rw [Val.lookup_prepend] at hl; cases δ₀ <;> simp only [Val.lookup] at hl <;> try contradiction
      · simp [Val.containsLoanMut, ih₀ hl]
      · simp [Val.containsLoanMut, ih₁ hl]

private theorem val_containsSym_of_lookup_lift {v u : Val} {vh : ValHole} {σ : SymId}
    (hl : v.lookup vh = some u) (hc : u.containsSym σ = Bool.true) :
    v.containsSym σ = Bool.true := by
  induction v generalizing vh with
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | symB _ _ | ignored _ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, _, rfl⟩
    · cases hl; exact hc
    · rw [Val.lookup_prepend] at hl; cases δ₀ <;> cases hl
  | left z _ ih | right z _ ih | borrowMut _ z ih | loanShr _ z ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · cases hl; exact hc
    · rw [Val.lookup_prepend] at hl; cases δ₀ <;> simp only [Val.lookup] at hl <;> try contradiction
      exact ih hl
  | pair z₀ z₁ ih₀ ih₁ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · cases hl; exact hc
    · rw [Val.lookup_prepend] at hl; cases δ₀ <;> simp only [Val.lookup] at hl <;> try contradiction
      · simp [Val.containsSym, ih₀ hl]
      · simp [Val.containsSym, ih₁ hl]

private theorem val_containsSym_of_update_lift {v w v' : Val} {vh : ValHole} {σ : SymId}
    (hu : v.update vh w = some v') (hc : v'.containsSym σ = Bool.true) :
    v.containsSym σ = Bool.true ∨ w.containsSym σ = Bool.true := by
  induction v generalizing vh v' with
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | symB _ _ | ignored _ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, _, rfl⟩
    · cases hu; exact .inr hc
    · rw [Val.update_prepend] at hu; cases δ₀ <;> cases hu
  | left z _ ih | right z _ ih | borrowMut _ z ih | loanShr _ z ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · cases hu; exact .inr hc
    · rw [Val.update_prepend] at hu
      cases δ₀ <;> simp only [Option.map_eq_some_iff] at hu <;> try contradiction
      rcases hu with ⟨z', hup, rfl⟩
      exact (ih hup (by simpa [Val.containsSym] using hc)).imp (fun h => by simp [Val.containsSym, h]) id
  | pair z₀ z₁ ih₀ ih₁ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · cases hu; exact .inr hc
    · rw [Val.update_prepend] at hu
      cases δ₀ <;> simp only [Option.map_eq_some_iff] at hu <;> try contradiction
      · rcases hu with ⟨z₀', hup, rfl⟩
        simp only [Val.containsSym, Bool.or_eq_true] at hc
        rcases hc with h0 | h1
        · exact (ih₀ hup h0).imp (fun h => by simp [Val.containsSym, h]) id
        · exact .inl (by simp [Val.containsSym, h1])
      · rcases hu with ⟨z₁', hup, rfl⟩
        simp only [Val.containsSym, Bool.or_eq_true] at hc
        rcases hc with h0 | h1
        · exact .inl (by simp [Val.containsSym, h0])
        · exact (ih₁ hup h1).imp (fun h => by simp [Val.containsSym, h]) id

private theorem translateValITree_of_strip_bot_or_loanMut_lift {Ω : State} {v : Val} {τ₀ : Ty}
    {k : SemEnv Eff → LeanDev.ITree.ITree (LeanDev.ITree.BaseE ⊕ₑ Eff) DataVal}
    (hst : v.stripLoans = .bot τ₀ ∨ ∃ ℓ₀, v.stripLoans = .loanMut ℓ₀ τ₀)
    (htr : TranslateValITree Ω v k) :
    ∀ ρ, k ρ = LeanDev.ITree.ITree.ret (defaultDataVal τ₀) := by
  induction htr with
  | loanShr _ _ ih => exact ih hst
  | bot _ => rcases hst with h | ⟨_, h⟩ <;> cases h; intro _; rfl
  | loanMut _ _ => rcases hst with h | ⟨_, h⟩ <;> cases h; intro _; rfl
  | lit _ | rawPtr _ _ _ | sym _ _ | symB _ _ | pair _ _ | left _ _ | right _ _ | borrowMut _ _
  | borrowShr _ _ _ | borrowRes _ _ _ | ignored _ =>
    rcases hst with h | ⟨_, h⟩ <;> cases h

section NestedGroupA2

variable {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
  {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]

omit [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem OwnValFrac.wp_holeToITreeState_eq_ret_lift {γt : LLBC.ThreadId}
    {L : Loan → LLBC.Loan} {S : ShrCtx} {Ω : State} {ρ : SemEnv Eff}
    {h : Hole} {id : Ident} {v : Val} {f : FracMap} {v_llbc : LLBC.Val} {hv_root hu : DataVal}
    {S_sym : SymCtx}
    {k : SemEnv Eff → LeanDev.ITree.ITree (LeanDev.ITree.BaseE ⊕ₑ Eff) DataVal}
    (hna : h.insideAbs = Bool.false) (hr : h.root = .id id)
    (hlook : Ω.lookup h = some v) (htr : holeToITreeState Ω h = some k)
    (hρ : ρ.vars.lookup? (identKey id) = some hv_root)
    (hlk : dataValLookup? hv_root (holeToValHole h) = some hu) :
    OwnValFrac (GF := GF) γt L S ρ.vars f v v_llbc hu S_sym ⊢
      ⌜k ρ = LeanDev.ITree.ITree.ret hu⌝ := by
  iintro H
  icases OwnValFrac.valMatchesLLBC $$ H with %hm
  have hsym := valMatchesLLBC_sym_lookup_of_stripLoans_lift hm
  ipureintro
  refine holeToITreeState_eq_ret htr ?_
  dsimp only [readHoleStateData?]
  rw [hlook, Option.map_some]
  cases hst : v.stripLoans with
  | sym σ τ => exact hsym.1 σ τ hst
  | symB σ τ => exact hsym.2.1 σ τ hst
  | borrowMut ℓ w =>
    cases w with
    | sym σ τ => exact hsym.2.2.1 ℓ σ τ hst
    | symB σ τ => exact hsym.2.2.2 ℓ σ τ hst
    | _ => exact evalHolePrevData?_of_dataValLookup_lift hna hr hρ hlk
  | bot τ =>
    dsimp only [holeToITreeState] at htr; rw [hlook, Option.map_some, hst] at htr; cases htr
  | loanMut ℓ τ =>
    dsimp only [holeToITreeState] at htr; rw [hlook, Option.map_some, hst] at htr; cases htr
  | _ => exact evalHolePrevData?_of_dataValLookup_lift hna hr hρ hlk

omit [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem OwnValLoanFrac.wp_holeToITreeState_eq_ret_lift {γt : LLBC.ThreadId}
    {L : Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx} {Ω : State} {ρ : SemEnv Eff}
    {h : Hole} {id : Ident} {v : Val} {fb fl : FracMap} {v_llbc : LLBC.Val} {hv_root hu : DataVal}
    {k : SemEnv Eff → LeanDev.ITree.ITree (LeanDev.ITree.BaseE ⊕ₑ Eff) DataVal}
    (hna : h.insideAbs = Bool.false) (hr : h.root = .id id)
    (hlook : Ω.lookup h = some v) (htr : holeToITreeState Ω h = some k)
    (hρ : ρ.vars.lookup? (identKey id) = some hv_root)
    (hlk : dataValLookup? hv_root (holeToValHole h) = some hu) :
    OwnValLoanFrac (GF := GF) γt L S ρ.vars fb fl v v_llbc hu S_sym ⊢
      ⌜k ρ = LeanDev.ITree.ITree.ret hu⌝ := by
  iintro H
  iapply (OwnValFrac.wp_holeToITreeState_eq_ret_lift hna hr hlook htr hρ hlk)
  unfold OwnValFrac; iexists fl; iexact H

private theorem OwnValLoanFrac.fml_of_bot_or_loanMut_hv_lift {γt : LLBC.ThreadId}
    {L : Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx}
    {ρ : DataEnv} {fb fl : FracMap} {v : Val} {u_llbc : LLBC.Val} {hu : DataVal}
    (hbl : (∃ τ₀, v = .bot τ₀) ∨ (∃ ℓ₀ τ₀, v = .loanMut ℓ₀ τ₀)) (hw : DataVal) :
    OwnValLoanFrac (GF := GF) γt L S ρ fb fl v u_llbc hu S_sym ⊢
      OwnValLoanFrac γt L S ρ fb fl v u_llbc hw S_sym := by
  rcases hbl with ⟨τ₀, rfl⟩ | ⟨ℓ₀, τ₀, rfl⟩ <;> dsimp only [OwnValLoanFrac] <;> exact .rfl

private theorem fml_ownValLoanFrac_to_ownValFrac_lift {γt : LLBC.ThreadId}
    {L : Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx}
    {ρ : DataEnv} {fb fl : FracMap} {v : Val} {v_llbc : LLBC.Val} {hv : DataVal} :
    OwnValLoanFrac (GF := GF) γt L S ρ fb fl v v_llbc hv S_sym ⊢ OwnValFrac γt L S ρ fb v v_llbc hv S_sym := by
  unfold OwnValFrac; iintro H; iexists fl; iexact H

private theorem OwnIdEntry.mk_some_loc_lift {γt : LLBC.ThreadId} {L : Loan → LLBC.Loan}
    {S : ShrCtx} {S_sym : SymCtx} {ρ : DataEnv}
    {uMap : Unnamed → Option LLBC.Unnamed} {bMap : Var → Option PL.BlockId}
    {fracs loanFracs : Ident → FracMap} {id : Ident} {v : Val} {v_llbc : LLBC.Val} {hv : DataVal}
    {loc : LLBC.Iris.RtLoc}
    (hloc : idRtLoc? uMap bMap id = some loc)
    (hρ : v.isBot = Bool.false → ρ.lookup? (identKey id) = some hv) :
    (loc ↦llbc[γt] v_llbc) -∗ OwnValLoanFrac γt L S ρ (fracs id) (loanFracs id) v v_llbc hv S_sym -∗
      OwnIdEntry (GF := GF) γt L S S_sym ρ uMap bMap fracs loanFracs id v := by
  iintro Hpt Hvf
  iapply (OwnIdEntry_equiv id v).mpr
  iexists v_llbc, hv
  isplitl []
  · ipureintro
    refine ⟨?_, fun h => (by rw [hloc] at h; cases h), hρ⟩
    cases id with
    | var _ => rw [hloc]; rfl
    | unnamed _ => trivial
  isplitl [Hpt]
  · rw [hloc]
    iapply (show (loc ↦llbc[γt] v_llbc) ⊢ optPointsToLoc (GF := GF) γt (some loc) v_llbc by
      dsimp only [optPointsToLoc]; exact .rfl) $$ Hpt
  · iexact Hvf

private theorem llbcThread_move_to_anon_bupd_lift {γt : LLBC.ThreadId}
    {loc : LLBC.Iris.RtLoc} {v_loc v_loc' u : LLBC.Val} {vh : LLBC.ValHole} {τ_llbc : LLBC.Ty}
    (hlook : v_loc.lookup vh = some u) (hloan : u.hasOuterLoan = Bool.false)
    (hupd : v_loc.update vh (.bot τ_llbc) = some v_loc') (hsz : u.sizeof = τ_llbc.sizeof)
    (hnotShr : vh.insideSharedValue = Bool.false) :
    ⊢@{IProp GF} LLBC.Iris.LLBCThread γt -∗ (loc ↦llbc[γt] v_loc) ==∗
      LLBC.Iris.LLBCThread γt ∗ ∃ u_anon, (loc ↦llbc[γt] v_loc') ∗ (u_anon ↦anon[γt] u) := by
  unfold LLBC.Iris.LLBCThread LLBC.Iris.pointsToAnon LLBC.Iris.pointsToLoc
  iintro ⟨%Ω, %hwf, Hloc, Hcells, Hna⟩ Hloc_pt
  icases ghost_map_lookup $$ Hloc Hloc_pt with %hget
  have hisLLBC_loc : v_loc.isLLBC = Bool.true := hwf loc v_loc hget
  have hisLLBC_u : u.isLLBC = Bool.true := LLBC.Val.lookup_isLLBC hisLLBC_loc hlook
  have hisLLBC_loc' : v_loc'.isLLBC = Bool.true := LLBC.Val.update_isLLBC hisLLBC_loc rfl hupd
  have hsz_loc' : v_loc'.sizeof = v_loc.sizeof :=
    LLBC.Val.update_sizeof_eq hlook hupd (by simp [LLBC.Val.sizeof, hsz])
  have hcells_acc := LLBC.Iris.ownStateCells_insert_acc (GF := GF) (γt := γt) hget
  unfold LLBC.Iris.locCells at hcells_acc
  icases hcells_acc $$ Hcells with ⟨⟨Hsz, Hv⟩, Hclose_s⟩
  icases LLBC.Iris.ownValCellsOpt_lookup_acc vh hlook hnotShr $$ Hv with ⟨%a?, _, Hu, Hclose_v⟩
  let u_anon := Ω.freshAnon
  have hfresh : Ω (.anon u_anon) = none := Ω.get?_freshAnon
  have hne : (LLBC.Iris.RtLoc.anon u_anon) ≠ loc := fun heq => by
    change Ω.get? loc = some v_loc at hget; rw [← heq] at hget
    change Ω (.anon u_anon) = some v_loc at hget; rw [hfresh] at hget; cases hget
  have hfresh' : (Ω.set loc v_loc') (.anon u_anon) = none := by
    rw [LLBC.Iris.RtStateLLBC.set_ne _ _ hne, hfresh]
  imod (ghost_map_update v_loc') $$ Hloc Hloc_pt with ⟨Hloc₁, Hloc_pt'⟩
  imod (ghost_map_insert (.anon u_anon) u hfresh') $$ Hloc₁ with ⟨Hloc₂, Hanon_pt⟩
  imodintro
  cases a? with
  | none =>
    dsimp only [LLBC.Iris.ownValCellsOpt]
    isplitr [Hloc_pt' Hanon_pt]
    · iexists ((Ω.set loc v_loc').set (.anon u_anon) u); iframe Hna
      isplit; · ipureintro; exact LLBC.Iris.RtStateWF.update_loc₂ hwf hisLLBC_loc' hisLLBC_u
      isplitl [Hloc₂]; · dsimp only [LLBC.Iris.RtStateLLBC.set]; iexact Hloc₂
      · iapply (LLBC.Iris.ownStateCells_insert hfresh').mpr
        isplitl [Hu]
        · unfold LLBC.Iris.locCells LLBC.Iris.locSizeTok LLBC.Iris.RtLoc.toAddr? LLBC.Iris.ownValCellsOpt
          isplit; · ipureintro; trivial
          · iexact Hu
        · iapply Hclose_s $$ %v_loc'; rw [hsz_loc']; iframe Hsz
          iapply Hclose_v $$ %(.bot τ_llbc) %v_loc' []
          · ipureintro; exact ⟨by simp [LLBC.Val.sizeof, hsz], hupd⟩
          · dsimp only [LLBC.Iris.ownValCellsOpt, LLBC.Iris.ownValCellsNoAddr]; ipureintro; trivial
    · iexists u_anon; iframe Hloc_pt' Hanon_pt
  | some a =>
    dsimp only [LLBC.Iris.ownValCellsOpt]
    icases LLBC.Iris.valCells_split_concretizes hloan $$ Hu with ⟨⟨%vs, #Hvc, Hsl⟩, Hno⟩
    icases LLBC.Iris.HasValConcretizes.length_eq $$ Hvc with %hlen_u
    isplitr [Hloc_pt' Hanon_pt]
    · iexists ((Ω.set loc v_loc').set (.anon u_anon) u); iframe Hna
      isplit; · ipureintro; exact LLBC.Iris.RtStateWF.update_loc₂ hwf hisLLBC_loc' hisLLBC_u
      isplitl [Hloc₂]; · dsimp only [LLBC.Iris.RtStateLLBC.set]; iexact Hloc₂
      · iapply (LLBC.Iris.ownStateCells_insert hfresh').mpr
        isplitl [Hno]
        · unfold LLBC.Iris.locCells LLBC.Iris.locSizeTok LLBC.Iris.RtLoc.toAddr? LLBC.Iris.ownValCellsOpt
          isplit; · ipureintro; trivial
          · iexact Hno
        · iapply Hclose_s $$ %v_loc'; rw [hsz_loc']; iframe Hsz
          iapply Hclose_v $$ %(.bot τ_llbc) %v_loc' []
          · ipureintro; exact ⟨by simp [LLBC.Val.sizeof, hsz], hupd⟩
          · dsimp only [LLBC.Iris.ownValCellsOpt, LLBC.Iris.ownValCells]; iexists vs; iframe Hsl
            ipureintro; exact hlen_u.trans hsz
    · iexists u_anon; iframe Hloc_pt' Hanon_pt

private theorem optPointsToLoc_move_to_anon_lift {γt : LLBC.ThreadId} {E : CoPset}
    (loc? : Option LLBC.Iris.RtLoc) {v_loc v_loc' u : LLBC.Val} {vh : LLBC.ValHole} {τ_llbc : LLBC.Ty}
    (hlook : v_loc.lookup vh = some u) (hloan : u.hasOuterLoan = Bool.false)
    (hupd : v_loc.update vh (.bot τ_llbc) = some v_loc') (hsz : u.sizeof = τ_llbc.sizeof)
    (hnotShr : vh.insideSharedValue = Bool.false) :
    ⊢@{IProp GF} optPointsToLoc γt loc? v_loc -∗
      LLBC.Iris.LUpd γt E iprop(∃ u_anon? : Option LLBC.Unnamed,
        ⌜(loc? = none → u_anon? = none) ∧ (loc?.isSome = Bool.true → u_anon?.isSome = Bool.true)⌝ ∗
        optPointsToLoc γt loc? v_loc' ∗
        optPointsToLoc γt (u_anon?.map LLBC.Iris.RtLoc.anon) u) := by
  cases loc? with
  | none =>
    iintro _; iapply LLBC.Iris.LUpd_intro; iexists none
    isplitl []; · ipureintro; exact ⟨fun _ => rfl, fun h => by cases h⟩
    isplitl []; · simp only [optPointsToLoc]; iempintro
    · simp only [Option.map_none, optPointsToLoc]; iempintro
  | some loc =>
    iintro Hpt; dsimp only [optPointsToLoc]
    ihave Hmv := (LLBC.Iris.LUpd_bupd (llbcThread_move_to_anon_bupd_lift hlook hloan hupd hsz hnotShr)) $$ Hpt
    imod Hmv with ⟨%u_anon, Hpt', Hanon⟩
    iapply LLBC.Iris.LUpd_intro; iexists (some u_anon)
    isplitl []; · ipureintro; exact ⟨(fun h => by cases h), fun _ => rfl⟩
    dsimp only [Option.map_some, optPointsToLoc, LLBC.Iris.pointsToAnon]; iframe Hpt' Hanon

private theorem llbcThread_pin_holeAddr_LUpd_lift {γt : LLBC.ThreadId} {E : CoPset}
    {loc : LLBC.Iris.RtLoc} {dq : DFrac} {v_loc u : LLBC.Val} {vh : LLBC.ValHole}
    (hlook : v_loc.lookup vh = some u) (haddr : llbcHoleHasAddr loc vh = Bool.true)
    (hnotShr : vh.insideSharedValue = Bool.false := by rfl) :
    ⊢@{IProp GF} (loc ↦llbc[γt]{dq} v_loc) -∗
      LLBC.Iris.LUpd γt E iprop((loc ↦llbc[γt]{dq} v_loc) ∗ ∃ a : PL.Addr, LLBC.Iris.HasHoleAddr loc v_loc vh a) := by
  iintro Hpt; unfold LLBC.Iris.LUpd; iintro Hth
  icases llbcThread_pin_holeAddr hlook haddr hnotShr $$ Hth Hpt with ⟨Hth, Hpt, %a, #Ha⟩
  imodintro; iframe Hth Hpt; iexists a; iexact Ha

omit [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem freshMutLoan_wp_prep_lift {γt : LLBC.ThreadId} {R : Type}
    {L : Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx}
    {qTargets f_total : FracMap} {Ω_l : State} {ρ : SemEnv Eff}
    {h : Hole} {id_r : Ident} {v_r v : Val} {u : Unnamed} {fb : FracMap}
    {u_llbc : LLBC.Val} {hv_r hu : DataVal}
    {f_v : SemEnv Eff → LeanDev.ITree.ITree (LeanDev.ITree.BaseE ⊕ₑ Eff) DataVal}
    {k_r : ContITree Eff R} {τ : Ty}
    (hunique : Ω_l.UniqueLoanShr) (hnotInAbs : h.insideAbs = Bool.false)
    (hnotInShr : h.insideSharedValue = Bool.false) (hroot : h.root = .id id_r)
    (hne_u : id_r ≠ .unnamed u) (hlook : Ω_l.lookup h = some v)
    (hget : Ω_l id_r = some v_r) (hvl : v_r.lookup (holeToValHole h) = some v)
    (he : HoleOrValITree Ω_l h v f_v)
    (hshr_some : ∀ ℓ', (∃ id w, Ω_l id = some w ∧ w.containsLoanShr ℓ' = Bool.true) → (f_total ℓ').isSome = Bool.true)
    (hqt_no : ∀ ℓ' q, qTargets ℓ' = some q → ¬ Ω_l.containsLoanShr ℓ')
    (hS : ∀ ℓ', (f_total ℓ').isSome = Bool.true → (S ℓ').isSome = Bool.true)
    (hagree : ShrCtxLocalEvalAgree qTargets Ω_l ρ.vars S)
    (hρ_r : v_r.isBot = Bool.false → ρ.vars.lookup? (identKey id_r) = some hv_r)
    (hvl_hv : dataValLookup? hv_r (holeToValHole h) = some hu) :
    OwnValFrac (GF := GF) γt L S ρ.vars fb v u_llbc hu S_sym ⊢
      ⌜∃ (hv_u hw_id hv_r' : DataVal) (ρ' : SemEnv Eff),
        LeanDev.ITree.ITree.bind (f_v ρ) (freshMutLoanContLift h v τ u k_r ρ) = k_r ρ' ∧
        (∀ σ, ρ'.vars.lookup? (.sym σ) = ρ.vars.lookup? (.sym σ)) ∧
        ρ'.backs = ρ.backs ∧
        (∀ id', id' ≠ .unnamed u → id' ≠ id_r →
          ρ'.vars.lookup? (identKey id') = ρ.vars.lookup? (identKey id')) ∧
        ρ'.vars.lookup? (.anon u) = some hv_u ∧
        (v_r.isBot = Bool.false → ρ'.vars.lookup? (identKey id_r) = some hv_r') ∧
        dataValUpdate? hv_r (holeToValHole h) hw_id = some hv_r' ∧
        (freshMutLoanIsBotIdLift h v = Bool.true → v_r.isBot = Bool.true ∧ ρ'.vars.lookup? (identKey id_r) = some hv_r') ∧
        (freshMutLoanIsBotIdLift h v = Bool.false → hv_r' = hv_r ∧ v_r.isBot = Bool.false) ∧
        (hv_u = hu ∨ (∃ τ₀, v = .bot τ₀) ∨ (∃ ℓ₀ τ₀, v = .loanMut ℓ₀ τ₀))⌝ := by
  have hvh_ns := holeToValHole_insideSharedValue_of_insideShared_lift hnotInShr
  have hne_var_u : ∀ id', id' ≠ .unnamed u → identKey id' ≠ .anon u := fun id' hnu hc => by
    cases id' with | var _ => simp [identKey] at hc | unnamed u' => exact hnu (congrArg Ident.unnamed (VarKey.anon.inj hc))
  have hnbot_of_step : ∀ {h' δ'}, h = .step h' δ' → v_r.isBot = Bool.false := by
    intro h' δ' heq; subst heq; cases v_r with
    | bot τr => exfalso; exact absurd hvl (by rw [holeToValHole, val_lookup_bot_eq_none_of_step_lift]; simp)
    | _ => rfl
  iintro Hvf
  cases he with
  | someHole hsome =>
    have hv_nbot : v.isBot = Bool.false := by
      dsimp only [holeToITreeState] at hsome; rw [hlook, Option.map_some] at hsome
      cases hs : v.stripLoans with
      | bot _ => simp [hs] at hsome
      | _ => cases v <;> simp [Val.stripLoans] at hs <;> rfl
    have hnb_r : v_r.isBot = Bool.false := by
      cases v_r with
      | bot τr =>
        exfalso
        cases hh_eq : holeToValHole h with
        | here => rw [hh_eq] at hvl; cases hvl; cases hv_nbot
        | step vh' δ' => rw [hh_eq, val_lookup_bot_eq_none_of_step_lift] at hvl; cases hvl
      | _ => rfl
    icases (OwnValFrac.wp_holeToITreeState_eq_ret_lift hnotInAbs hroot hlook hsome (hρ_r hnb_r) hvl_hv) $$ Hvf with %hk_ret
    ipureintro
    let ρ' := ρ.setVar (.anon u) hu
    refine ⟨hu, hu, hv_r, ρ', ?_, (fun σ => by simp [ρ', SemEnv.setVar, DataEnv.lookup?_set]),
      rfl,
      (fun id' hnu _ => by simp [ρ', SemEnv.setVar, DataEnv.lookup?_set, hne_var_u id' hnu]),
      by simp [ρ', SemEnv.setVar, DataEnv.lookup?_set],
      (fun _ => by simp [ρ', SemEnv.setVar, DataEnv.lookup?_set, hne_var_u id_r hne_u, hρ_r hnb_r]),
      dataValUpdate?_self hv_r (holeToValHole h) hvl_hv,
      (fun hm => by
        exfalso; cases h with
        | id _ => simp [freshMutLoanIsBotIdLift, hv_nbot] at hm
        | abs _ _ | step _ _ => simp [freshMutLoanIsBotIdLift] at hm),
      (fun _ => ⟨rfl, hnb_r⟩), .inl rfl⟩
    · simp only [hk_ret, LeanDev.ITree.bind_ret, freshMutLoanContLift]
      cases h with
      | id _ => simp [hv_nbot, ρ']
      | abs _ _ | step _ _ => rfl
  | noneHole hnone htr_v =>
    obtain ⟨τ₀, hst⟩ := holeToITreeState_none_strip_lift hnotInAbs hlook hnone
    have hbl := not_loanShr_of_strip_bot_or_loanMut_agree_lift hunique hget hvl hvh_ns
      hshr_some hqt_no hS hagree hst
    have hf_ret : f_v ρ = LeanDev.ITree.ITree.ret (defaultDataVal τ₀) :=
      translateValITree_of_strip_bot_or_loanMut_lift hst htr_v ρ
    ipureintro
    cases h with
    | abs _ _ => simp [Hole.insideAbs] at hnotInAbs
    | id id_root =>
      dsimp only [Hole.root] at hroot; cases hroot; dsimp only [holeToValHole] at hvl hvl_hv; cases hvl
      rcases hbl with rfl | ⟨ℓ₀, rfl⟩
      · let hv_u := defaultDataVal τ₀; let hv_r' := defaultDataVal τ
        let ρ' := (ρ.setVar (.anon u) hv_u).setVar (identKey id_r) hv_r'
        have hnu_id : identKey id_r ≠ .anon u := hne_var_u id_r hne_u
        refine ⟨hv_u, hv_r', hv_r', ρ', ?_, (fun σ => by simp [ρ', SemEnv.setVar, DataEnv.lookup?_set]),
          rfl,
          (fun id' hnu hnr => by
            have hid_ne : identKey id' ≠ identKey id_r := fun hc => hnr (identKey_inj.mp hc)
            simp [ρ', SemEnv.setVar, DataEnv.lookup?_set, hid_ne, hne_var_u id' hnu]),
          by simp [ρ', SemEnv.setVar, DataEnv.lookup?_set, hnu_id.symm],
          (fun hb => by simp [Val.isBot] at hb), rfl,
          (fun _ => ⟨rfl, by simp [ρ', SemEnv.setVar, DataEnv.lookup?_set]⟩),
          (fun hm => by simp [freshMutLoanIsBotIdLift, Val.isBot] at hm), .inr (.inl ⟨τ₀, rfl⟩)⟩
        simp only [hf_ret, LeanDev.ITree.bind_ret, freshMutLoanContLift, Val.isBot, ↓reduceIte]; rfl
      · let hv_u := defaultDataVal τ₀; let ρ' := ρ.setVar (.anon u) hv_u
        refine ⟨hv_u, hu, hv_r, ρ', ?_, (fun σ => by simp [ρ', SemEnv.setVar, DataEnv.lookup?_set]),
          rfl,
          (fun id' hnu _ => by simp [ρ', SemEnv.setVar, DataEnv.lookup?_set, hne_var_u id' hnu]),
          by simp [ρ', SemEnv.setVar, DataEnv.lookup?_set],
          (fun _ => by simp [ρ', SemEnv.setVar, DataEnv.lookup?_set, hne_var_u id_r hne_u, hρ_r rfl]),
          dataValUpdate?_self hv_r (holeToValHole (.id id_r)) hvl_hv,
          (fun hm => by simp [freshMutLoanIsBotIdLift, Val.isBot] at hm),
          (fun _ => ⟨rfl, rfl⟩), .inr (.inr ⟨ℓ₀, τ₀, rfl⟩)⟩
        simp only [hf_ret, LeanDev.ITree.bind_ret, freshMutLoanContLift, Val.isBot, Bool.false_eq_true, ↓reduceIte]; rfl
    | step h' δ' =>
      have hnb_r : v_r.isBot = Bool.false := hnbot_of_step rfl
      let hv_u := defaultDataVal τ₀; let ρ' := ρ.setVar (.anon u) hv_u
      refine ⟨hv_u, hu, hv_r, ρ', ?_, (fun σ => by simp [ρ', SemEnv.setVar, DataEnv.lookup?_set]),
        rfl,
        (fun id' hnu _ => by simp [ρ', SemEnv.setVar, DataEnv.lookup?_set, hne_var_u id' hnu]),
        by simp [ρ', SemEnv.setVar, DataEnv.lookup?_set],
        (fun _ => by simp [ρ', SemEnv.setVar, DataEnv.lookup?_set, hne_var_u id_r hne_u, hρ_r hnb_r]),
        dataValUpdate?_self hv_r (holeToValHole (.step h' δ')) hvl_hv,
        (fun hm => by simp [freshMutLoanIsBotIdLift] at hm),
        (fun _ => ⟨rfl, hnb_r⟩), .inr (hbl.elim (fun h => .inl ⟨τ₀, h⟩) (fun ⟨ℓ₀, h⟩ => .inr ⟨ℓ₀, τ₀, h⟩))⟩
      simp only [hf_ret, LeanDev.ITree.bind_ret, freshMutLoanContLift]; rfl

theorem OwnStateNested_env_repack_lift {γt : LLBC.ThreadId} {M : CoPset}
    {bMap : Var → Option PL.BlockId} {qTargets : FracMap}
    {L_ext : Loan → Option LLBC.Loan} {S_ext : ShrCtx} {ctx : NestedResCtx GF}
    {L L' : Loan → LLBC.Loan} {S S' : ShrCtx} {S_sym S_sym' : SymCtx}
    {uMap' : Unnamed → Option LLBC.Unnamed}
    {fracs' loanFracs' : Ident → FracMap}
    {fracsReq fracsOut : AbsId → FracMap}
    {f_pool' : FracMap} {ls_pool' : List Loan}
    {edges : List (HandoffEdge GF)}
    {Ω_l Ω_r : State} {ρ ρ' : SemEnv Eff} {S_sym_ext : SymCtx}
    (hwf' : NestedReorgBaseWF Ω_r ρ')
    (hExt' : ExtSymCtxPin S_sym_ext S_sym' Ω_r)
    (h_abs_eq : Ω_r.abs = Ω_l.abs)
    (hnd : (Ω_l.abs.map RegionAbs.absId).Nodup)
    (hsb_nd' : (stateValSymBs Ω_r).Nodup)
    (hsb_some' : ∀ σ ∈ stateValSymBs Ω_r, (S_sym' σ).isSome = Bool.true)
    (hproj_some' : ∀ A ∈ Ω_r.abs, ∀ p ∈ A.projs, p.isPending = Bool.false →
      ∃ sr, S_sym' p.symId = some sr ∧
        (p.ty.hasShrBorrows = Bool.false → ShrSpineOK p.ty sr.lv = Bool.true))
    (hls' : ls_pool'.Nodup)
    (hcov' : ∀ ℓ, (f_pool' ℓ).isSome = Bool.true → ℓ ∈ ls_pool')
    (hpool_res' : ∀ ℓ, Ω_r.containsLoanShr ℓ → optFracIsPos (f_pool' ℓ))
    (hshr_e' : ∀ ℓ, (∃ id v, Ω_r id = some v ∧ v.containsLoanShr ℓ = Bool.true) →
      FracMap.add f_pool' (FracMap.add (foldEnvFrac Ω_r.env fracs') (foldAbsFrac Ω_r.abs fracsOut)) ℓ =
        foldEnvFrac Ω_r.env loanFracs' ℓ)
    (hshr_a' : ∀ ℓ, ∀ A ∈ Ω_r.abs, A.containsLoanShr ℓ = Bool.true →
      optQpLe (fracsReq A.absId ℓ)
        (FracMap.add f_pool' (FracMap.add (foldEnvFrac Ω_r.env fracs') (foldAbsFrac Ω_r.abs fracsOut)) ℓ))
    (hqt' : ∀ ℓ q, qTargets ℓ = some q → Ω_r.containsBorrowShrRes ℓ ∧ ¬ Ω_r.containsLoanShr ℓ ∧
      FracMap.add f_pool' (FracMap.add (foldEnvFrac Ω_r.env fracs') (foldAbsFrac Ω_r.abs fracsOut)) ℓ = some q)
    (hS' : ∀ ℓ, (FracMap.add f_pool' (FracMap.add (foldEnvFrac Ω_r.env fracs')
      (foldAbsFrac Ω_r.abs fracsOut)) ℓ).isSome = Bool.true → (S' ℓ).isSome = Bool.true)
    (hval' : ∀ ℓ v_shr, Ω_r.findSharedLoanVal? ℓ = some v_shr →
      ∃ u_pl hv_s, S' ℓ = some (u_pl, hv_s) ∧ u_pl.hasNoLoanShr = Bool.true ∧
        ValMatchesLLBCShr L' S' ρ'.vars v_shr u_pl hv_s S_sym')
    (hagree' : ShrCtxLocalEvalAgree qTargets Ω_r ρ'.vars S')
    (hL_ext' : ∀ ℓ ℓ_pl, L_ext ℓ = some ℓ_pl →
      Ω_r.containsLoan ℓ ∧ ¬ Ω_r.containsLoanShr ℓ ∧ ¬ Ω_r.containsLoanMut ℓ ∧ L' ℓ = ℓ_pl)
    (hS_ext' : ∀ ℓ us, S_ext ℓ = some us → (qTargets ℓ).isSome = Bool.true ∧ S' ℓ = some us)
    (hdag : ∀ P ∈ Ω_l.abs,
      (ctx.consumers P.absId).Nodup ∧
      (∀ cid, cid ∈ ctx.consumers P.absId ↔ ∃ C ∈ Ω_l.abs, C.absId = cid ∧ P.absId ∈ C.waitsOn) ∧
      (∀ cid, ctx.edgeChildTys P.absId cid = P.edgeOutTysFor cid) ∧
      ctx.consumers P.absId = P.consumers)
    (hedges : HandoffEdgesWF Ω_l edges)
    (hback_abs : ∀ A ∈ Ω_l.abs, ρ'.getBack A.absId = ρ.getBack A.absId)
    (hL_abs : ∀ A ∈ Ω_l.abs, ∀ ℓ, A.containsLoan ℓ = Bool.true → L' ℓ = L ℓ)
    (hS_abs : ∀ A ∈ Ω_l.abs, ∀ ℓ, A.containsLoan ℓ = Bool.true → S' ℓ = S ℓ)
    (hsym_abs : ∀ A ∈ Ω_l.abs, ∀ σ, A.containsProjsSym σ = Bool.true → S_sym' σ = S_sym σ)
    (Hsb_step : symRawShrBagOf (GF := GF) γt S_sym (stateValSymBs Ω_l) ⊢
      symRawShrBagOf γt S_sym' (stateValSymBs Ω_r)) :
    ([∗map] id ↦ v ∈ Ω_r.env, OwnIdEntry γt L' S' S_sym' ρ'.vars uMap' bMap fracs' loanFracs' id v) -∗
      OwnAbsListNested γt M L S S_sym ρ ctx fracsReq fracsOut Ω_l.abs
        (edgesExtraOuts edges) (edgesExtraIns edges)
        (edgesExtraShrOuts edges) (edgesExtraShrIns edges) -∗
      shrTokBag γt L' S' f_pool' ls_pool' -∗
      symRawShrBagOf γt S_sym (stateValSymBs Ω_l) -∗
      ⌜NestedReorgBaseWF Ω_r ρ'⌝ ∗
        OwnStateNestedBaseFrameAt γt M bMap qTargets L_ext S_ext ctx Ω_r ρ' S_sym_ext := by
  have hedges' : HandoffEdgesWF Ω_r edges := fun e he => by
    obtain ⟨⟨P, hP, hPid⟩, ⟨C, hC, hCid, hCw⟩⟩ := hedges e he
    exact ⟨⟨P, h_abs_eq ▸ hP, hPid⟩, ⟨C, h_abs_eq ▸ hC, hCid, hCw⟩⟩
  iintro Henv' Habs Hpool' Hsb
  isplitl []; · ipureintro; exact hwf'
  unfold OwnStateNestedBaseFrameAt OwnStateNested
  iexists L', S', S_sym', uMap', fracs', loanFracs', fracsReq, fracsOut, f_pool', ls_pool'
  isplitl []; · ipureintro; exact hExt'
  iexists edges
  isplitl []
  · ipureintro
    exact ⟨⟨h_abs_eq ▸ hnd, hsb_nd', hsb_some', hproj_some', hls', hcov', hpool_res',
      hshr_e', hshr_a', hqt', hS', hval', hagree', hL_ext', hS_ext',
      h_abs_eq ▸ hdag⟩, hedges'⟩
  isplitl [Henv']; · iexact Henv'
  isplitl [Habs]
  · rw [h_abs_eq]
    iapply (OwnAbsListNested.congr_symCtx hsym_abs)
    iapply (OwnAbsListNested.congr_shrCtx hS_abs)
    iapply (OwnAbsListNested.congr_loanMap hL_abs)
    iapply (OwnAbsListNested.congr_env (ρ := ρ) (ρ' := ρ') hback_abs) $$ Habs
  isplitl [Hpool']; · iexact Hpool'
  · iapply Hsb_step; iexact Hsb

theorem stateRel_moveValue_nested_sound {γt : LLBC.ThreadId} {M : CoPset} {R : Type}
    {bMap : Var → Option PL.BlockId} {qTargets : FracMap}
    {L_ext : Loan → Option LLBC.Loan} {S_ext : ShrCtx} {ctx : NestedResCtx GF}
    {Ω_l Ω₁ : State} {ρ : SemEnv Eff} {h : Hole} {v : Val} {u : Unnamed} {τ : Ty}
    {f_v : SemEnv Eff → LeanDev.ITree.ITree (LeanDev.ITree.BaseE ⊕ₑ Eff) DataVal}
    {k_r : SemEnv Eff → LeanDev.ITree.ITree (LeanDev.ITree.BaseE ⊕ₑ Eff) R}
    {Φ_fail : LeanDev.ITree.Iris.FailPost GF} {Φ : R → IProp GF}
    (hwf : NestedReorgBaseWF Ω_l ρ)
    (hlook : Ω_l.lookup h = some v) (hnoOuterLoan : v.hasOuterLoan = Bool.false)
    (hnotInBor : h.insideBorrowedValue = Bool.false) (hnotInAbs : h.insideAbs = Bool.false)
    (hupd : Ω_l.update h (.bot τ) = some Ω₁) (hfresh : Ω₁ (.unnamed u) = none)
    (he : HoleOrValITree Ω_l h v f_v) (hsize : v.sizeof = τ.sizeof)
    (hnotBot : v.isBot = Bool.false) (hty : EqUpToRegions (stateValTy Ω_l v) τ)
    {S_sym_ext : SymCtx} :
    OwnStateNestedBaseFrameAt (GF := GF) γt M bMap qTargets L_ext S_ext ctx Ω_l ρ S_sym_ext -∗
      LeanDev.ITree.Iris.wpMWithFail M Φ_fail
        (LeanDev.ITree.ITree.bind (f_v ρ) fun hv => k_r (ρ.setVar (.anon u) hv)) Φ -∗
      LLBC.Iris.LUpd γt M iprop(
        ∃ ρ', ⌜NestedReorgBaseWF (Ω₁.set (.unnamed u) v) ρ'⌝ ∗
          OwnStateNestedBaseFrameAt γt M bMap qTargets L_ext S_ext ctx (Ω₁.set (.unnamed u) v) ρ' S_sym_ext ∗
          LeanDev.ITree.Iris.wpMWithFail M Φ_fail (k_r ρ') Φ) := by
  obtain ⟨id_r, v_r, v_r', hroot, hget, hvl, hvu, rfl⟩ := id_lookup_update_of_insideAbs_false hnotInAbs hlook hupd
  have hne_u : id_r ≠ .unnamed u := by rintro rfl; rw [State.set_self] at hfresh; cases hfresh
  have hfresh_l : Ω_l (.unnamed u) = none := by simpa [State.set_ne _ _ hne_u.symm] using hfresh
  have hv_nbot : v.isBot = Bool.false := hnotBot
  have hnbot_r : v_r.isBot = Bool.false := by
    cases v_r with
    | bot _ =>
      rcases Hole.ValHole.cases_head (holeToValHole h) with h0 | ⟨δ₀, _, h0⟩
      · rw [h0] at hvl; cases hvl; exact hv_nbot
      · rw [h0, Val.lookup_prepend] at hvl; cases δ₀ <;> cases hvl
    | _ => rfl
  obtain ⟨k_s, hk_s⟩ := holeToITreeState_isSome_move_lift (Eff := Eff) hnotInAbs hlook hnoOuterLoan hnotBot
  cases he with
  | noneHole hnone _ => rw [hk_s] at hnone; cases hnone
  | someHole hsome =>
    have hvh_ns := holeToValHole_insideSharedValue_false_lift hnotInBor
    iintro Hframe Hwp
    icases OwnStateNestedBaseFrameAt.destr $$ Hframe with
      ⟨%L, %S, %S_sym, %uMap, %fracsEnv, %loanFracsEnv, %fracsReq, %fracsOut,
        %f_pool, %ls_pool, %edges, %hExt, ⟨%hp, %hedges⟩, Henv, Habs, Hpool, Hsb⟩
    rcases hp with ⟨hnd, hsb_nd, hsb_some, hproj_some, hls_nd, hcov, hpool_res, hshr_e, hshr_a,
      hqt, hS, hval, hagree, hL_ext, hS_ext, hdag⟩
    icases (BI.BigSepM.bigSepM_delete (M := StateF) hget).1 $$ Henv with ⟨Hid, Hrest⟩
    icases OwnIdEntry.lookup_acc hvl hvh_ns $$ Hid with
      ⟨%v_llbc, %hv_r, %u_llbc, %hu, %fb_u, %fb_ctx, %fl_u, %fl_ctx, %loc?,
        ⟨%hloc_eq, _, %hρ_r, %hvl_llbc, %hvl_hv, %hfb_id, %hfl_id, %hno_r⟩, Hpt, Hvf_u, Hclose_id⟩
    icases ((BI.and_intro .rfl (OwnValLoanFrac.wp_holeToITreeState_eq_ret_lift
      hnotInAbs hroot hlook hsome (hρ_r hnbot_r) hvl_hv)).trans BI.persistent_and_sep_mp) $$ Hvf_u with
      ⟨Hvf_u, %hk_ret⟩
    irevert Hwp
    rw [hk_ret, LeanDev.ITree.bind_ret]
    iintro Hwp
    icases ((BI.and_intro .rfl (OwnValLoanFrac.hasOuterLoan_false hnoOuterLoan)).trans
      BI.persistent_and_sep_mp) $$ Hvf_u with ⟨Hvf_u, %hno_llbc⟩
    icases ((BI.and_intro .rfl OwnValLoanFrac.sizeof_eq).trans BI.persistent_and_sep_mp) $$ Hvf_u with
      ⟨Hvf_u, %hsz_llbc⟩
    have hsz_bot : u_llbc.sizeof = (toLLBCTy τ).sizeof := hsz_llbc.trans (hsize.trans (sizeof_toLLBCTy τ).symm)
    let ρ' := ρ.setVar (.anon u) hu
    have hρ_sym : ∀ σ, ρ'.vars.lookup? (.sym σ) = ρ.vars.lookup? (.sym σ) := fun σ => by
      simp [ρ', SemEnv.setVar, DataEnv.lookup?_set]
    have hwf' := hwf.preserves_moveValue hlook hnoOuterLoan hnotInBor hnotInAbs hupd hfresh
      (.someHole hsome) hsize hnotBot hty hρ_sym
    let Ω_r := (Ω_l.set id_r v_r').set (.unnamed u) v
    have hfind_st := state_move_noShr_findSharedLoanVal?_lift hwf.uniqueLoanShr hwf'.uniqueLoanShr
      hget hvl hvu hvh_ns hfresh hne_u (fun _ => rfl) (fun _ _ => Iff.rfl)
    ihave Hvf_bot : OwnValLoanFrac (GF := GF) γt L S ρ.vars FracMap.empty FracMap.empty (.bot τ) (.bot (toLLBCTy τ)) hu S_sym $$ []
    · iapply (OwnValLoanFrac.of_bot τ hu)
    ihave Hupd_llbc := Hclose_id $$ %(.bot τ) %(.bot (toLLBCTy τ)) %hu %FracMap.empty %FracMap.empty %v_r' []
      Hvf_bot
    · ipureintro; exact ⟨hvu, fun hn => valHasNoBorrowMutAndLoans_of_update (hno_r hn) rfl hvu⟩
    icases Hupd_llbc with ⟨%v_llbc', %hv_r', ⟨%hvu_llbc, %hvu_hv⟩, Hclose_id'⟩
    have hhv_r_eq : hv_r' = hv_r := by
      rw [dataValUpdate?_self hv_r (holeToValHole h) hvl_hv] at hvu_hv; cases hvu_hv; rfl
    subst hv_r'
    ihave Hmv := (optPointsToLoc_move_to_anon_lift loc? hvl_llbc hno_llbc hvu_llbc hsz_bot
      (toLLBCValHole_insideBorrowedValue_false_lift hnotInBor)) $$ Hpt
    imod Hmv with ⟨%u_anon?, ⟨%hnone_eq, %hsome_eq⟩, Hpt', Hanon⟩
    ihave Hid' : OwnIdEntry (GF := GF) γt L S S_sym ρ.vars uMap bMap
        (fun id' => if id' == id_r then FracMap.add FracMap.empty fb_ctx else fracsEnv id')
        (fun id' => if id' == id_r then FracMap.add FracMap.empty fl_ctx else loanFracsEnv id') id_r v_r' $$
        [Hclose_id' Hpt']
    · iapply Hclose_id' $$ Hpt'
      ipureintro; exact fun _ => hρ_r hnbot_r
    let uMap' : Unnamed → Option LLBC.Unnamed := fun u' => if u' == u then u_anon? else uMap u'
    let fracs' : Ident → FracMap := fun id' =>
      if id' == .unnamed u then fb_u else if id' == id_r then fb_ctx else fracsEnv id'
    let loanFracs' : Ident → FracMap := fun id' =>
      if id' == .unnamed u then fl_u else if id' == id_r then fl_ctx else loanFracsEnv id'
    have hid_ρ : ∀ id' w, Ω_l id' = some w → id' ≠ .unnamed u →
        w.isBot = Bool.false → ρ'.vars.lookup? (identKey id') = ρ.vars.lookup? (identKey id') := by
      intro id' w _ hnu _
      have hnv : identKey id' ≠ .anon u := by
        cases id' with | var _ => simp | unnamed u' => intro hc; exact hnu (congrArg Ident.unnamed (VarKey.anon.inj hc))
      simp [ρ', SemEnv.setVar, DataEnv.lookup?_set, hnv]
    ihave Hw : OwnIdEntry (GF := GF) γt L S S_sym ρ'.vars uMap' bMap fracs' loanFracs' (.unnamed u) v $$ [Hvf_u Hanon]
    · dsimp only [OwnIdEntry, OwnAnonEntry, uMap', fracs', loanFracs']; simp only [beq_self_eq_true, ↓reduceIte]
      cases hu_a : u_anon? with
      | none =>
        have hloc_none : loc? = none := by
          cases hl : loc? with
          | none => rfl
          | some _ => have hs := hsome_eq (by rw [hl]; rfl); rw [hu_a] at hs; cases hs
        iexists u_llbc, hu; isplitl []
        · ipureintro; exact ⟨by
            cases hnbv : valHasNoBorrowMutAndLoans v with
            | true => rfl
            | false => exfalso; exact absurd (valHasNoBorrowMutAndLoans_lookup_false_lift hvl hnbv) (by simp [hno_r hloc_none]),
            fun _ => by simp [ρ', SemEnv.setVar, DataEnv.lookup?_set]⟩
        · iapply (OwnValLoanFrac.congr_env fun σ _ => (hρ_sym σ).symm) $$ Hvf_u
      | some u_anon =>
        iexists u_llbc, hu; isplitl []
        · ipureintro; exact fun _ => by simp [ρ', SemEnv.setVar, DataEnv.lookup?_set]
        · isplitl [Hanon]
          · iapply (show optPointsToLoc (GF := GF) γt (Option.map LLBC.Iris.RtLoc.anon (some u_anon)) u_llbc ⊢
              (u_anon ↦anon[γt] u_llbc) by dsimp only [Option.map_some, optPointsToLoc, LLBC.Iris.pointsToAnon]; exact .rfl) $$ Hanon
          · iapply (OwnValLoanFrac.congr_env fun σ _ => (hρ_sym σ).symm) $$ Hvf_u
    ihave Hid'' : OwnIdEntry (GF := GF) γt L S S_sym ρ'.vars uMap' bMap fracs' loanFracs' id_r v_r' $$ [Hid']
    · iapply (OwnIdEntry.congr_env (fun _ => hid_ρ id_r v_r hget hne_u hnbot_r) fun σ _ => (hρ_sym σ).symm)
      iapply (OwnIdEntry.congr_uMap (uMap := uMap) (uMap' := uMap') fun u' he => by
        have hne : u' ≠ u := fun h => hne_u (he.trans (congrArg Ident.unnamed h)); simp [uMap', hne])
      iapply (OwnIdEntry.congr_frac (by simp [fracs', hne_u, FracMap.empty_add])
        (by simp [loanFracs', hne_u, FracMap.empty_add])) $$ Hid'
    ihave Hrest' : ([∗map] k ↦ x ∈ Iris.Std.PartialMap.delete (M := StateF) Ω_l.env id_r,
        OwnIdEntry γt L S S_sym ρ'.vars uMap' bMap fracs' loanFracs' k x) $$ [Hrest]
    · iapply (BI.BigSepM.bigSepM_mono fun {k x} hgd => ?_) $$ Hrest
      rw [Iris.Std.LawfulPartialMap.get?_delete (M := StateF)] at hgd
      split at hgd
      · cases hgd
      · rename_i hne_id
        have hne_id' : k ≠ id_r := Ne.symm hne_id
        have hne_uk : k ≠ .unnamed u := fun he => by
          subst he; change Ω_l (.unnamed u) = some x at hgd; rw [hfresh_l] at hgd; cases hgd
        iintro Hk
        iapply (OwnIdEntry.congr_frac (uMap := uMap') (fracs := fracsEnv) (loanFracs := loanFracsEnv)
          (by simp [fracs', hne_uk, hne_id']) (by simp [loanFracs', hne_uk, hne_id']))
        iapply (OwnIdEntry.congr_uMap (fracsEnv := fracsEnv) (loanFracsEnv := loanFracsEnv) (uMap := uMap) (uMap' := uMap') fun u' he => by
          have : u' ≠ u := fun h => hne_uk (he.trans (congrArg Ident.unnamed h)); simp [uMap', this])
        iapply (OwnIdEntry.congr_env (uMap := uMap) (fracsEnv := fracsEnv) (loanFracsEnv := loanFracsEnv)
          (fun hb => hid_ρ k x hgd hne_uk hb) fun σ _ => (hρ_sym σ).symm)
        iexact Hk
    ihave Henv' : ([∗map] k ↦ x ∈ Ω_r.env, OwnIdEntry γt L S S_sym ρ'.vars uMap' bMap fracs' loanFracs' k x) $$ [Hw Hid'' Hrest']
    · rw [show Ω_r.env = Iris.Std.PartialMap.insert (M := StateF) (Ω_l.set id_r v_r').env (.unnamed u) v from rfl]
      iapply (BI.BigSepM.bigSepM_insert (M := StateF) hfresh).mpr
      isplitl [Hw]; · iexact Hw
      · dsimp only [State.set]
        iapply (BI.BigSepM.bigSepM_insert_delete (M := StateF)).mpr; iframe Hid'' Hrest'
    have hfold_fb : foldEnvFrac Ω_r.env fracs' = foldEnvFrac Ω_l.env fracsEnv :=
      foldEnvFrac_move_lift fracsEnv fb_u fb_ctx hget hfb_id hfresh hne_u
    have hfold_fl : foldEnvFrac Ω_r.env loanFracs' = foldEnvFrac Ω_l.env loanFracsEnv :=
      foldEnvFrac_move_lift loanFracsEnv fl_u fl_ctx hget hfl_id hfresh hne_u
    have hsb_perm : (stateValSymBs Ω_r).Perm (stateValSymBs Ω_l) := by
      dsimp only [stateValSymBs, Ω_r, State.set]
      have h1 := stateEnvSymBs_insert (v := v) hfresh
      have h2 := stateEnvSymBs_insert_delete (env := Ω_l.env) (id := id_r) (w := v_r')
      have h3 := stateEnvSymBs_delete hget
      have h_split := valAllSymBs_split_of_update_lift hvl hvu rfl
      have h_env : (stateEnvSymBs (Iris.Std.PartialMap.insert (M := StateF)
          (Iris.Std.PartialMap.insert (M := StateF) Ω_l.env id_r v_r') (.unnamed u) v)).Perm
          (stateEnvSymBs Ω_l.env) := by
        refine (h1.trans ?_).trans h3.symm
        refine (h2.append_left _).trans ?_
        rw [← List.append_assoc]
        exact (List.perm_append_comm.append_right _).trans (h_split.append_right _)
      exact h_env.append_right _
    have h_abs_eq : Ω_r.abs = Ω_l.abs := rfl
    have hcs_st : ∀ ℓ', Ω_r.containsLoanShr ℓ' → Ω_l.containsLoanShr ℓ' := by
      intro ℓ' hc'; rcases hc' with ⟨id', w', hg', hcw'⟩ | hA
      · simp only [Ω_r, State.set_apply] at hg'; split at hg'
        · cases hg'; exact .inl ⟨id_r, v_r, hget, val_containsLoanShr_of_lookup_lift hvl hcw'⟩
        · split at hg'
          · cases hg'
            rcases containsLoanShr_of_val_update hvu hcw' with h0 | h1
            · exact .inl ⟨id_r, v_r, hget, h0⟩
            · simp [Val.containsLoanShr] at h1
          · exact .inl ⟨id', w', hg', hcw'⟩
      · exact .inr (h_abs_eq ▸ hA)
    have hbr_st : ∀ ℓ', Ω_l.containsBorrowShrRes ℓ' → Ω_r.containsBorrowShrRes ℓ' := by
      intro ℓ' hc'; rcases hc' with ⟨id', w', hg', hcw'⟩ | hA
      · by_cases hid' : id' = id_r
        · subst hid'; rw [hget] at hg'; cases hg'
          cases hcv : v.containsBorrowShrRes ℓ'
          · exact .inl ⟨id', v_r', by simp [Ω_r, State.set_ne _ _ hne_u],
              containsBorrowShrRes_of_val_lookup_update_false hvl hvu hcv hcw'⟩
          · exact .inl ⟨.unnamed u, v, by simp [Ω_r], hcv⟩
        · have hnu' : id' ≠ .unnamed u := fun he => by subst he; rw [hfresh_l] at hg'; cases hg'
          exact .inl ⟨id', w', by simp [Ω_r, State.set_ne _ _ hnu', State.set_ne _ _ hid', hg'], hcw'⟩
      · exact .inr (h_abs_eq ▸ hA)
    have hcl_st : ∀ ℓ', Ω_l.containsLoan ℓ' → Ω_r.containsLoan ℓ' := by
      intro ℓ' hc'; rcases hc' with ⟨id', w', hg', hcw'⟩ | hA
      · by_cases hid' : id' = id_r
        · subst hid'; rw [hget] at hg'; cases hg'
          cases hcv : v.containsLoan ℓ'
          · exact .inl ⟨id', v_r', by simp [Ω_r, State.set_ne _ _ hne_u],
              containsLoan_of_val_lookup_update_false hvl hvu hcv hcw'⟩
          · exact .inl ⟨.unnamed u, v, by simp [Ω_r], hcv⟩
        · have hnu' : id' ≠ .unnamed u := fun he => by subst he; rw [hfresh_l] at hg'; cases hg'
          exact .inl ⟨id', w', by simp [Ω_r, State.set_ne _ _ hnu', State.set_ne _ _ hid', hg'], hcw'⟩
      · exact .inr (h_abs_eq ▸ hA)
    have hclm_st : ∀ ℓ', Ω_r.containsLoanMut ℓ' → Ω_l.containsLoanMut ℓ' := by
      intro ℓ' hc'; rcases hc' with ⟨id', w', hg', hcw'⟩ | hA
      · simp only [Ω_r, State.set_apply] at hg'; split at hg'
        · cases hg'; exact .inl ⟨id_r, v_r, hget, val_containsLoanMut_of_lookup_lift hvl hcw'⟩
        · split at hg'
          · cases hg'
            rcases containsLoanMut_of_val_update hvu hcw' with h0 | h1
            · exact .inl ⟨id_r, v_r, hget, h0⟩
            · simp [Val.containsLoanMut] at h1
          · exact .inl ⟨id', w', hg', hcw'⟩
      · exact .inr (h_abs_eq ▸ hA)
    have hExt' : ExtSymCtxPin S_sym_ext S_sym Ω_r := fun σ sr hs => by
      obtain ⟨⟨B, hB, τ₀, R, hp₀⟩, hnopl, hnv, hSσ⟩ := hExt σ sr hs
      refine ⟨⟨B, h_abs_eq ▸ hB, τ₀, R, hp₀⟩, by simpa [h_abs_eq] using hnopl, fun hc => hnv ?_, hSσ⟩
      rcases hc with ⟨id', w', hg', hcw'⟩ | hA
      · simp only [Ω_r, State.set_apply] at hg'; split at hg'
        · cases hg'; exact .inl ⟨id_r, v_r, hget, val_containsSym_of_lookup_lift hvl hcw'⟩
        · split at hg'
          · cases hg'
            rcases val_containsSym_of_update_lift hvu hcw' with h0 | h1
            · exact .inl ⟨id_r, v_r, hget, h0⟩
            · simp [Val.containsSym] at h1
          · exact .inl ⟨id', w', hg', hcw'⟩
      · exact .inr (h_abs_eq ▸ hA)
    iapply LLBC.Iris.LUpd_intro
    iexists ρ'
    ihave ⟨%hwf_out, Hframe_out⟩ := (OwnStateNested_env_repack_lift
      (M := M) (L_ext := L_ext) (ctx := ctx) (fracsReq := fracsReq) (fracsOut := fracsOut)
      (ρ := ρ) (L' := L) (S' := S) (S_sym' := S_sym) (uMap' := uMap') (fracs' := fracs')
      (loanFracs' := loanFracs') (f_pool' := f_pool) (ls_pool' := ls_pool)
      hwf' hExt' h_abs_eq hnd (hsb_perm.nodup_iff.mpr hsb_nd)
      (fun σ hm => hsb_some σ (hsb_perm.subset hm)) (by simpa [h_abs_eq] using hproj_some) hls_nd hcov
      (fun ℓ hc => hpool_res ℓ (hcs_st ℓ hc))
      (fun ℓ' ⟨id', w', hg', hcw'⟩ => by
        rw [h_abs_eq, hfold_fb, hfold_fl]
        simp only [State.set_apply] at hg'; split at hg'
        · cases hg'; exact hshr_e ℓ' ⟨id_r, v_r, hget, val_containsLoanShr_of_lookup_lift hvl hcw'⟩
        · split at hg'
          · cases hg'
            rcases containsLoanShr_of_val_update hvu hcw' with h0 | h1
            · exact hshr_e ℓ' ⟨id_r, v_r, hget, h0⟩
            · simp [Val.containsLoanShr] at h1
          · exact hshr_e ℓ' ⟨id', w', hg', hcw'⟩)
      (fun ℓ' B hB hc => by rw [h_abs_eq, hfold_fb]; exact hshr_a ℓ' B hB hc)
      (fun ℓ' q' hq' => by
        obtain ⟨hbor, hnoc, hft⟩ := hqt ℓ' q' hq'
        rw [h_abs_eq, hfold_fb]
        exact ⟨hbr_st ℓ' hbor, fun hc => hnoc (hcs_st ℓ' hc), hft⟩)
      (fun ℓ' hs => by rw [h_abs_eq, hfold_fb] at hs; exact hS ℓ' hs)
      (fun ℓ' v_s hfs => by
        rw [hfind_st ℓ'] at hfs
        obtain ⟨u_pl, hv_s, hSℓ, hns, hm⟩ := hval ℓ' v_s hfs
        exact ⟨u_pl, hv_s, hSℓ, hns, hm.congr_env fun σ _ => (hρ_sym σ).symm⟩)
      ((hagree.congr_env fun σ _ => (hρ_sym σ).symm).congr_state (fun ℓ' _ _ => hfind_st ℓ') (fun ℓ' _ => hfind_st ℓ'))
      (fun ℓ' ℓ_pl hLe => by
        obtain ⟨hcl, hnshr, hnmut, hLeq⟩ := hL_ext ℓ' ℓ_pl hLe
        exact ⟨hcl_st ℓ' hcl, fun hc => hnshr (hcs_st ℓ' hc), fun hc => hnmut (hclm_st ℓ' hc), hLeq⟩)
      hS_ext hdag hedges (fun _ _ => rfl) (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl)
      (fun _ _ _ _ => rfl) (symRawShrBagOf_perm hsb_perm).2) $$ Henv' Habs Hpool Hsb
    isplitl []; · ipureintro; exact hwf_out
    isplitl [Hframe_out]; · iexact Hframe_out
    · iexact Hwp

theorem stateRel_freshMutLoan_nested_sound {γt : LLBC.ThreadId} {M : CoPset} {R : Type}
    {bMap : Var → Option PL.BlockId} {qTargets : FracMap}
    {L_ext : Loan → Option LLBC.Loan} {S_ext : ShrCtx} {ctx : NestedResCtx GF}
    {Ω_l Ω₁ : State} {ρ : SemEnv Eff} {h : Hole} {v : Val} {ℓ : Loan} {τ : Ty} {u : Unnamed}
    {f_v : SemEnv Eff → LeanDev.ITree.ITree (LeanDev.ITree.BaseE ⊕ₑ Eff) DataVal}
    {k_r : ContITree Eff R} {Φ_fail : LeanDev.ITree.Iris.FailPost GF} {Φ : R → IProp GF}
    (hwf : NestedReorgBaseWF Ω_l ρ) (hlook : Ω_l.lookup h = some v) (hfreshLoan : Ω_l.FreshLoan ℓ)
    (hupd : Ω_l.update h (.loanMut ℓ τ) = some Ω₁) (hfreshAnon : Ω₁ (.unnamed u) = none)
    (he : HoleOrValITree Ω_l h v f_v) (hsize : v.sizeof = τ.sizeof)
    (hnotInShr : h.insideSharedValue = Bool.false) (hnotInAbs : h.insideAbs = Bool.false)
    (hty : EqUpToRegions (stateValTy Ω_l v) τ) (haddr : holeHasLLBCAddr h = Bool.true)
    {S_sym_ext : SymCtx} :
    OwnStateNestedBaseFrameAt (GF := GF) γt M bMap qTargets L_ext S_ext ctx Ω_l ρ S_sym_ext -∗
      LeanDev.ITree.Iris.wpMWithFail M Φ_fail
        (LeanDev.ITree.ITree.bind (f_v ρ) (fun dv =>
          let ρ' := ρ.setVar (.anon u) dv
          match h with
          | .id id_root =>
            if v.isBot then k_r (ρ'.setVar (identKey id_root) (defaultDataVal τ)) else k_r ρ'
          | _ => k_r ρ')) Φ -∗
      LLBC.Iris.LUpd γt M iprop(
        ∃ ρ', ⌜NestedReorgBaseWF (Ω₁.set (.unnamed u) (.borrowMut ℓ v)) ρ'⌝ ∗
          OwnStateNestedBaseFrameAt γt M bMap qTargets L_ext S_ext ctx (Ω₁.set (.unnamed u) (.borrowMut ℓ v)) ρ' S_sym_ext ∗
          LeanDev.ITree.Iris.wpMWithFail M Φ_fail (k_r ρ') Φ) := by
  obtain ⟨id_r, v_r, v_r', hroot, hget, hvl, hvu, rfl⟩ := id_lookup_update_of_insideAbs_false hnotInAbs hlook hupd
  have hne_u : id_r ≠ .unnamed u := by rintro rfl; rw [State.set_self] at hfreshAnon; cases hfreshAnon
  have hfresh_l : Ω_l (.unnamed u) = none := by simpa [State.set_ne _ _ hne_u.symm] using hfreshAnon
  have hvh_ns := holeToValHole_insideSharedValue_of_insideShared_lift hnotInShr
  iintro Hframe Hwp
  icases OwnStateNestedBaseFrameAt.destr $$ Hframe with
    ⟨%L, %S, %S_sym, %uMap, %fracsEnv, %loanFracsEnv, %fracsReq, %fracsOut,
      %f_pool, %ls_pool, %edges, %hExt, ⟨%hp, %hedges⟩, Henv, Habs, Hpool, Hsb⟩
  rcases hp with ⟨hnd, hsb_nd, hsb_some, hproj_some, hls_nd, hcov, hpool_res, hshr_e, hshr_a,
    hqt, hS, hval, hagree, hL_ext, hS_ext, hdag⟩
  icases (BI.BigSepM.bigSepM_delete (M := StateF) hget).1 $$ Henv with ⟨Hid, Hrest⟩
  icases (OwnIdEntry_equiv id_r v_r).mp $$ Hid with ⟨%v_llbc, %hv_r, ⟨%hvar_ok, %hno_r, %hρ_r⟩, Hpt, Hvf⟩
  icases (OwnValLoanFrac.lookup_update_acc hvl hvh_ns) $$ Hvf with
    ⟨%u_llbc, %hu, %fb_u, %fb_ctx, %fl_u, %fl_ctx, ⟨%hvl_llbc, %hvl_hv, %hfb_id, %hfl_id, _⟩, Hvf_u, Hclose_vf⟩
  obtain ⟨loc, hloc_some, hha_llbc⟩ := holeHasLLBCAddr_spec_lift haddr hroot hvl
    (by cases id_r with | var _ => exact hvar_ok | unnamed _ => trivial) hno_r
  icases ((BI.and_intro .rfl OwnValLoanFrac.sizeof_eq).trans BI.persistent_and_sep_mp) $$ Hvf_u with
    ⟨Hvf_u, %hsz_llbc⟩
  have hsz_bot : u_llbc.sizeof = (toLLBCTy τ).sizeof := hsz_llbc.trans (hsize.trans (sizeof_toLLBCTy τ).symm)
  have hshr_some : ∀ ℓ', (∃ id w, Ω_l id = some w ∧ w.containsLoanShr ℓ' = Bool.true) →
      (FracMap.add f_pool (FracMap.add (foldEnvFrac Ω_l.env fracsEnv) (foldAbsFrac Ω_l.abs fracsOut)) ℓ').isSome
        = Bool.true := fun ℓ' hex => by
    dsimp only [FracMap.add]; exact fml_isSome_add_left_lift (hpool_res ℓ' (.inl hex)).isSome
  icases ((BI.and_intro .rfl (fml_ownValLoanFrac_to_ownValFrac_lift.trans
      (freshMutLoan_wp_prep_lift (k_r := k_r) (τ := τ) hwf.uniqueLoanShr hnotInAbs
        hnotInShr hroot hne_u hlook hget hvl he hshr_some (fun ℓ' q hq => (hqt ℓ' q hq).2.1) hS hagree hρ_r
        hvl_hv))).trans BI.persistent_and_sep_mp) $$ Hvf_u with
    ⟨Hvf_u, ⟨%hv_u, %hw_id, %hv_r', %ρ', ⟨%h_bind_eq, %h_sym, %h_backs, %h_rest_ρ, %h_u_ρ, %h_idr_ρ,
      %h_hv_upd, %h_bot_id, %h_nonbot_id, %h_u_eq⟩⟩⟩
  irevert Hwp
  have h_itree_eq :
      LeanDev.ITree.ITree.bind (f_v ρ) (fun dv =>
        let ρ₁ := ρ.setVar (.anon u) dv
        match h with
        | .id id_root =>
          if v.isBot then k_r (ρ₁.setVar (identKey id_root) (defaultDataVal τ)) else k_r ρ₁
        | _ => k_r ρ₁) = k_r ρ' := h_bind_eq
  rw [h_itree_eq]
  iintro Hwp
  ihave Hvf_back := Hclose_vf $$ %L %S %ρ.vars %v %u_llbc %hu %fb_u %fl_u %v_r [] Hvf_u
  · ipureintro; exact ⟨Val.update_self_of_lookup hvl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  icases Hvf_back with ⟨%v_llbc₀, %hv_r₀, ⟨%hvu0, %hhu0⟩, Hvf_all⟩
  rw [llbcVal_update_self_of_lookup hvl_llbc] at hvu0; cases hvu0
  rw [dataValUpdate?_self hv_r (holeToValHole h) hvl_hv] at hhu0; cases hhu0
  rw [← hfb_id, ← hfl_id]
  ihave Hpt_loc : (loc ↦llbc[γt] v_llbc) $$ [Hpt]
  · iapply (show optPointsToLoc (GF := GF) γt (idRtLoc? uMap bMap id_r) v_llbc ⊢ (loc ↦llbc[γt] v_llbc) by
      rw [hloc_some]; exact .rfl) $$ Hpt
  ihave Hpin := (llbcThread_pin_holeAddr_LUpd_lift hvl_llbc hha_llbc
    (toLLBCValHole_insideSharedValue_of_insideShared_lift hnotInShr)) $$ Hpt_loc
  imod Hpin with ⟨Hpt_loc, %a, #Hha⟩
  ihave Hmb := (LLBC.Iris.llbcThread_mutBorrow hvl_llbc hsz_bot
    (toLLBCValHole_insideSharedValue_of_insideShared_lift hnotInShr)) $$ Hha Hpt_loc
  imod Hmb with ⟨%ℓ_llbc, %u_anon, %v_llbc', %hvu_llbc, Hpt', Hanon, _, _⟩
  let L' : Loan → LLBC.Loan := fun ℓ' => if ℓ' == ℓ then ℓ_llbc else L ℓ'
  have hL'_fresh : ∀ ℓ', Ω_l.containsLoan ℓ' → L' ℓ' = L ℓ' := fun ℓ' hc => by
    have hne : ℓ' ≠ ℓ := fun he => hfreshLoan (he ▸ hc)
    simp [L', hne]
  have hwf' := hwf.preserves_freshMutLoan hlook hfreshLoan hupd hfreshAnon he hsize hnotInShr hnotInAbs hty haddr h_sym
  let Ω_r := (Ω_l.set id_r v_r').set (.unnamed u) (.borrowMut ℓ v)
  have hfind_st := state_move_noShr_findSharedLoanVal?_lift hwf.uniqueLoanShr hwf'.uniqueLoanShr
    hget hvl hvu hvh_ns hfreshAnon hne_u (fun ℓ₀ => by simp [Val.containsLoanShr])
    (fun ℓ₀ w => by simp [Val.findSharedLoan?])
  ihave Hvf_L' : OwnValLoanFrac (GF := GF) γt L' S ρ.vars (fracsEnv id_r) (loanFracsEnv id_r) v_r v_llbc hv_r S_sym $$ [Hvf_all]
  · iapply (OwnValLoanFrac.congr_loanMap (L₀ := L) (L₁ := L') fun ℓ' hc =>
      (hL'_fresh ℓ' (.inl ⟨id_r, v_r, hget, hc⟩)).symm) $$ Hvf_all
  icases (OwnValLoanFrac.lookup_update_acc hvl hvh_ns) $$ Hvf_L' with
    ⟨%u_llbc', %hu', %fb_u', %fb_ctx', %fl_u', %fl_ctx', ⟨%hvl_llbc', %hvl_hv', %hfb_id', %hfl_id', _⟩,
      Hvf_u', Hclose_vf'⟩
  rw [hvl_llbc] at hvl_llbc'; cases hvl_llbc'
  rw [hvl_hv] at hvl_hv'; cases hvl_hv'
  ihave Hvf_lm : OwnValLoanFrac (GF := GF) γt L' S ρ'.vars FracMap.empty FracMap.empty (.loanMut ℓ τ)
      (.loanMut ℓ_llbc (toLLBCTy τ)) hw_id S_sym $$ []
  · dsimp only [OwnValLoanFrac]; iexists toLLBCTy τ; ipureintro
    exact ⟨by simp [L'], sizeof_toLLBCTy τ, rfl, rfl⟩
  ihave Hvf_r'_out := Hclose_vf' $$ %L' %S %ρ'.vars %(.loanMut ℓ τ) %(.loanMut ℓ_llbc (toLLBCTy τ)) %hw_id
    %FracMap.empty %FracMap.empty %v_r' [] Hvf_lm
  · ipureintro
    exact ⟨hvu, fun _ _ => rfl, fun _ _ => rfl, fun σ _ => h_sym σ⟩
  icases Hvf_r'_out with ⟨%v_llbc₂, %hv_r₂, ⟨%hvu_llbc₂, %hvu_hv₂⟩, Hvf_r'⟩
  rw [hvu_llbc] at hvu_llbc₂; cases hvu_llbc₂
  rw [h_hv_upd] at hvu_hv₂; cases hvu_hv₂
  ihave Hvf_u_ad : OwnValLoanFrac (GF := GF) γt L' S ρ.vars fb_u' fl_u' v u_llbc hv_u S_sym $$ [Hvf_u']
  · rcases h_u_eq with rfl | hbl
    · iexact Hvf_u'
    · iapply (OwnValLoanFrac.fml_of_bot_or_loanMut_hv_lift hbl hv_u) $$ Hvf_u'
  let uMap' : Unnamed → Option LLBC.Unnamed := fun u' => if u' == u then some u_anon else uMap u'
  let fracs' : Ident → FracMap := fun id' =>
    if id' == .unnamed u then fb_u' else if id' == id_r then FracMap.add FracMap.empty fb_ctx' else fracsEnv id'
  let loanFracs' : Ident → FracMap := fun id' =>
    if id' == .unnamed u then fl_u' else if id' == id_r then FracMap.add FracMap.empty fl_ctx' else loanFracsEnv id'
  have hloc_is' : idRtLoc? uMap' bMap id_r = some loc := by
    cases id_r with
    | var _ => exact hloc_some
    | unnamed u' =>
      have hne_u' : u' ≠ u := fun he => hne_u (congrArg Ident.unnamed he)
      simpa [idRtLoc?, uMap', hne_u'] using hloc_some
  have hf_id_r : fracs' id_r = FracMap.add FracMap.empty fb_ctx' := by simp [fracs', hne_u]
  have hfl_id_r : loanFracs' id_r = FracMap.add FracMap.empty fl_ctx' := by simp [loanFracs', hne_u]
  ihave Hid' : OwnIdEntry (GF := GF) γt L' S S_sym ρ'.vars uMap' bMap fracs' loanFracs' id_r v_r' $$ [Hpt' Hvf_r']
  · iapply (OwnIdEntry.mk_some_loc_lift hloc_is' (fun _ => by
      cases hb : freshMutLoanIsBotIdLift h v with
      | true => exact (h_bot_id hb).2
      | false => exact h_idr_ρ (h_nonbot_id hb).2)) $$ Hpt'
    rw [hf_id_r, hfl_id_r]; iexact Hvf_r'
  ihave Hw : OwnIdEntry (GF := GF) γt L' S S_sym ρ'.vars uMap' bMap fracs' loanFracs' (.unnamed u) (.borrowMut ℓ v) $$
      [Hanon Hvf_u_ad]
  · iapply (OwnIdEntry_equiv (.unnamed u) (.borrowMut ℓ v)).mpr
    iexists (.borrowMut ℓ_llbc u_llbc), hv_u
    isplitl []
    · ipureintro; exact ⟨trivial, fun h => by simp [idRtLoc?, uMap'] at h, fun _ => h_u_ρ⟩
    isplitl [Hanon]
    · simp only [idRtLoc?, uMap', beq_self_eq_true, ↓reduceIte, Option.map_some, optPointsToLoc, LLBC.Iris.pointsToAnon]
      iexact Hanon
    · simp only [fracs', loanFracs', beq_self_eq_true, ↓reduceIte, OwnValLoanFrac]
      iexists u_llbc
      isplitl []; · ipureintro; simp [L']
      · iapply (OwnValLoanFrac.congr_env fun σ _ => (h_sym σ).symm) $$ Hvf_u_ad
  ihave Hrest' : ([∗map] k ↦ x ∈ Iris.Std.PartialMap.delete (M := StateF) Ω_l.env id_r,
      OwnIdEntry γt L' S S_sym ρ'.vars uMap' bMap fracs' loanFracs' k x) $$ [Hrest]
  · iapply (BI.BigSepM.bigSepM_mono fun {k x} hgd => ?_) $$ Hrest
    rw [Iris.Std.LawfulPartialMap.get?_delete (M := StateF)] at hgd
    split at hgd
    · cases hgd
    · rename_i hne_id
      have hne_id' : k ≠ id_r := Ne.symm hne_id
      have hne_uk : k ≠ .unnamed u := fun he => by
        subst he; change Ω_l (.unnamed u) = some x at hgd; rw [hfresh_l] at hgd; cases hgd
      iintro Hk
      iapply (OwnIdEntry.congr_frac (L := L') (uMap := uMap') (fracs := fracsEnv) (loanFracs := loanFracsEnv)
        (by simp [fracs', hne_uk, hne_id']) (by simp [loanFracs', hne_uk, hne_id']))
      iapply (OwnIdEntry.congr_uMap (L := L') (fracsEnv := fracsEnv) (loanFracsEnv := loanFracsEnv) (uMap := uMap) (uMap' := uMap') fun u' he => by
        have : u' ≠ u := fun h => hne_uk (he.trans (congrArg Ident.unnamed h)); simp [uMap', this])
      iapply (OwnIdEntry.congr_env (L := L') (uMap := uMap) (fracsEnv := fracsEnv) (loanFracsEnv := loanFracsEnv)
        (fun _ => h_rest_ρ k hne_uk hne_id') fun σ _ => (h_sym σ).symm)
      iapply (OwnIdEntry.congr_loanMap (L := L) (L' := L') (ρ := ρ.vars) (uMap := uMap) (fracsEnv := fracsEnv) (loanFracsEnv := loanFracsEnv)
        fun ℓ' hc => hL'_fresh ℓ' (.inl ⟨k, x, hgd, hc⟩))
      iexact Hk
  ihave Henv' : ([∗map] k ↦ x ∈ Ω_r.env, OwnIdEntry γt L' S S_sym ρ'.vars uMap' bMap fracs' loanFracs' k x) $$ [Hw Hid' Hrest']
  · rw [show Ω_r.env = Iris.Std.PartialMap.insert (M := StateF) (Ω_l.set id_r v_r').env (.unnamed u) (.borrowMut ℓ v) from rfl]
    iapply (BI.BigSepM.bigSepM_insert (M := StateF) hfreshAnon).mpr
    isplitl [Hw]; · iexact Hw
    · dsimp only [State.set]
      iapply (BI.BigSepM.bigSepM_insert_delete (M := StateF)).mpr; iframe Hid' Hrest'
  let f_pool' : FracMap := fun ℓ' => if ℓ' == ℓ then none else f_pool ℓ'
  ihave Hpool' : shrTokBag (GF := GF) γt L' S f_pool' ls_pool $$ [Hpool]
  · iapply (shrTokBag_congr_loanMap (L₀ := L) (L₁ := L') (f := f_pool') fun ℓ' _ hs => by
      have hne : ℓ' ≠ ℓ := fun he => by subst he; simp [f_pool'] at hs
      simp [L', hne])
    cases hf_ℓ : f_pool ℓ with
    | none =>
      have hfeq : f_pool' = f_pool := funext fun ℓ' => by by_cases h' : ℓ' = ℓ <;> simp [f_pool', h', hf_ℓ]
      rw [hfeq]; iexact Hpool
    | some q₀ =>
      icases (shrTokBag_extract_single γt L S hf_ℓ (hcov ℓ (by simp [hf_ℓ])) hls_nd).mp $$ Hpool with ⟨_, Hrp⟩
      iexact Hrp
  have hfold_fb : foldEnvFrac Ω_r.env fracs' = foldEnvFrac Ω_l.env fracsEnv :=
    foldEnvFrac_move_lift fracsEnv fb_u' (FracMap.add FracMap.empty fb_ctx') hget
      (by rw [FracMap.empty_add]; exact hfb_id') hfreshAnon hne_u
  have hfold_fl : foldEnvFrac Ω_r.env loanFracs' = foldEnvFrac Ω_l.env loanFracsEnv :=
    foldEnvFrac_move_lift loanFracsEnv fl_u' (FracMap.add FracMap.empty fl_ctx') hget
      (by rw [FracMap.empty_add]; exact hfl_id') hfreshAnon hne_u
  have hsb_perm : (stateValSymBs Ω_r).Perm (stateValSymBs Ω_l) := by
    have h1 : (stateEnvSymBs Ω_r.env).Perm
        (valAllSymBs (.borrowMut ℓ v) ++ stateEnvSymBs (Ω_l.set id_r v_r').env) :=
      stateEnvSymBs_insert hfreshAnon
    have h2 : (stateEnvSymBs (Ω_l.set id_r v_r').env).Perm
        (valAllSymBs v_r' ++ stateEnvSymBs (Iris.Std.PartialMap.delete (M := StateF) Ω_l.env id_r)) :=
      stateEnvSymBs_insert_delete
    have h3 : (stateEnvSymBs Ω_l.env).Perm
        (valAllSymBs v_r ++ stateEnvSymBs (Iris.Std.PartialMap.delete (M := StateF) Ω_l.env id_r)) :=
      stateEnvSymBs_delete hget
    have hp := valAllSymBs_split_of_update_lift hvl hvu (by simp [valAllSymBs])
    refine ((h1.trans ?_).trans (h3.symm)).append_right _
    have hperm_head : (valAllSymBs (.borrowMut ℓ v) ++ valAllSymBs v_r').Perm (valAllSymBs v_r' ++ valAllSymBs v) := by
      simpa [valAllSymBs] using List.perm_append_comm
    refine (h2.append_left _).trans ?_
    rw [← List.append_assoc]
    exact (hperm_head.append_right _).trans (hp.append_right _)
  have hcs_st : ∀ ℓ', Ω_r.containsLoanShr ℓ' → Ω_l.containsLoanShr ℓ' := by
    intro ℓ' hc'; rcases hc' with ⟨id', w', hg', hcw'⟩ | hA
    · simp only [Ω_r, State.set_apply] at hg'; split at hg'
      · cases hg'; exact .inl ⟨id_r, v_r, hget, val_containsLoanShr_of_lookup_lift hvl hcw'⟩
      · split at hg'
        · cases hg'
          rcases containsLoanShr_of_val_update hvu hcw' with h0 | h1
          · exact .inl ⟨id_r, v_r, hget, h0⟩
          · simp [Val.containsLoanShr] at h1
        · exact .inl ⟨id', w', hg', hcw'⟩
    · exact .inr hA
  have hne_of_cs : ∀ ℓ', Ω_r.containsLoanShr ℓ' → ℓ' ≠ ℓ := fun ℓ' hc he => by
    subst he
    rcases hcs_st ℓ' hc with ⟨id', w', hg', hc0⟩ | ⟨B, hB, hc0⟩
    · exact hfreshLoan (.inl ⟨id', w', hg', Val.containsLoan_of_containsLoanShr hc0⟩)
    · exact hfreshLoan (.inr ⟨B, hB, RegionAbs.containsLoan_of_containsLoanShr hc0⟩)
  have hbr_st : ∀ ℓ', Ω_l.containsBorrowShrRes ℓ' → Ω_r.containsBorrowShrRes ℓ' := by
    rintro ℓ' (⟨id₀, z₀, hg₀, hcz⟩ | ⟨B, hB, hcB⟩)
    · by_cases hid : id₀ = id_r
      · subst hid; rw [hget] at hg₀; cases hg₀
        cases hcv : v.containsBorrowShrRes ℓ'
        · exact .inl ⟨id₀, v_r', by rw [State.set_ne _ _ hne_u, State.set_self],
            containsBorrowShrRes_of_val_lookup_update_false hvl hvu hcv hcz⟩
        · exact .inl ⟨.unnamed u, .borrowMut ℓ v, State.set_self _ _ _, by simp [Val.containsBorrowShrRes, hcv]⟩
      · have hnu : id₀ ≠ .unnamed u := fun he => by subst he; rw [hfresh_l] at hg₀; cases hg₀
        exact .inl ⟨id₀, z₀, by rw [State.set_ne _ _ hnu, State.set_ne _ _ hid]; exact hg₀, hcz⟩
    · exact .inr ⟨B, hB, hcB⟩
  have hcl_mono : ∀ ℓ', Ω_l.containsLoan ℓ' → Ω_r.containsLoan ℓ' := by
    rintro ℓ' (⟨id₀, z₀, hg₀, hcz⟩ | ⟨B, hB, hcB⟩)
    · by_cases hid : id₀ = id_r
      · subst hid; rw [hget] at hg₀; cases hg₀
        cases hcv : v.containsLoan ℓ'
        · exact .inl ⟨id₀, v_r', by rw [State.set_ne _ _ hne_u, State.set_self],
            containsLoan_of_val_lookup_update_false hvl hvu hcv hcz⟩
        · exact .inl ⟨.unnamed u, .borrowMut ℓ v, State.set_self _ _ _, by simp [Val.containsLoan, hcv]⟩
      · have hnu : id₀ ≠ .unnamed u := fun he => by subst he; rw [hfresh_l] at hg₀; cases hg₀
        exact .inl ⟨id₀, z₀, by rw [State.set_ne _ _ hnu, State.set_ne _ _ hid]; exact hg₀, hcz⟩
    · exact .inr ⟨B, hB, hcB⟩
  have hclm_st : ∀ ℓ', ℓ' ≠ ℓ → Ω_r.containsLoanMut ℓ' → Ω_l.containsLoanMut ℓ' := by
    intro ℓ' hne hc'; rcases hc' with ⟨id', w', hg', hcw'⟩ | hA
    · simp only [Ω_r, State.set_apply] at hg'; split at hg'
      · cases hg'; exact .inl ⟨id_r, v_r, hget, val_containsLoanMut_of_lookup_lift hvl hcw'⟩
      · split at hg'
        · cases hg'
          rcases containsLoanMut_of_val_update hvu hcw' with h0 | h1
          · exact .inl ⟨id_r, v_r, hget, h0⟩
          · simp [Val.containsLoanMut, beq_false_of_ne hne] at h1
        · exact .inl ⟨id', w', hg', hcw'⟩
    · exact .inr hA
  have hft_ne : ∀ ℓ', ℓ' ≠ ℓ →
      FracMap.add f_pool' (FracMap.add (foldEnvFrac Ω_r.env fracs') (foldAbsFrac Ω_r.abs fracsOut)) ℓ' =
      FracMap.add f_pool (FracMap.add (foldEnvFrac Ω_l.env fracsEnv) (foldAbsFrac Ω_l.abs fracsOut)) ℓ' :=
    fun ℓ' hne => by
      have h_abs_eq : Ω_r.abs = Ω_l.abs := rfl
      rw [h_abs_eq, hfold_fb]; dsimp only [FracMap.add]; simp [f_pool', hne]
  have hExt' : ExtSymCtxPin S_sym_ext S_sym Ω_r := fun σ sr hs => by
    obtain ⟨⟨B, hB, τ₀, R, hp₀⟩, hnopl, hnv, hSσ⟩ := hExt σ sr hs
    refine ⟨⟨B, hB, τ₀, R, hp₀⟩, hnopl, fun hc => hnv ?_, hSσ⟩
    rcases hc with ⟨id', w', hg', hcw'⟩ | hA
    · simp only [Ω_r, State.set_apply] at hg'; split at hg'
      · cases hg'; exact .inl ⟨id_r, v_r, hget, val_containsSym_of_lookup_lift hvl hcw'⟩
      · split at hg'
        · cases hg'
          rcases val_containsSym_of_update_lift hvu hcw' with h0 | h1
          · exact .inl ⟨id_r, v_r, hget, h0⟩
          · simp [Val.containsSym] at h1
        · exact .inl ⟨id', w', hg', hcw'⟩
    · exact .inr hA
  iapply LLBC.Iris.LUpd_intro
  iexists ρ'
  ihave ⟨%hwf_out, Hframe_out⟩ := (OwnStateNested_env_repack_lift
    (M := M) (L_ext := L_ext) (ctx := ctx) (fracsReq := fracsReq) (fracsOut := fracsOut)
    (Ω_l := Ω_l) (Ω_r := Ω_r) (ρ := ρ) (L' := L') (S' := S) (S_sym' := S_sym) (uMap' := uMap') (fracs' := fracs')
    (loanFracs' := loanFracs') (f_pool' := f_pool') (ls_pool' := ls_pool)
    hwf' hExt' rfl hnd (hsb_perm.nodup_iff.mpr hsb_nd)
    (fun σ hm => hsb_some σ (hsb_perm.subset hm)) hproj_some hls_nd
    (fun ℓ' hs => hcov ℓ' (by by_cases h' : ℓ' = ℓ; subst h'; simp [f_pool'] at hs; simpa [f_pool', h'] using hs))
    (fun ℓ' hc => by simpa [f_pool', hne_of_cs ℓ' hc] using hpool_res ℓ' (hcs_st ℓ' hc))
    (fun ℓ' hex => by
      have hne := hne_of_cs ℓ' (.inl hex)
      rw [hft_ne ℓ' hne, hfold_fl]
      rcases hex with ⟨id', w', hg', hcw'⟩
      simp only [Ω_r, State.set_apply] at hg'; split at hg'
      · cases hg'; exact hshr_e ℓ' ⟨id_r, v_r, hget, val_containsLoanShr_of_lookup_lift hvl hcw'⟩
      · split at hg'
        · cases hg'
          rcases containsLoanShr_of_val_update hvu hcw' with h0 | h1
          · exact hshr_e ℓ' ⟨id_r, v_r, hget, h0⟩
          · simp [Val.containsLoanShr] at h1
        · exact hshr_e ℓ' ⟨id', w', hg', hcw'⟩)
    (fun ℓ' B hB hc => by
      have hne := hne_of_cs ℓ' (.inr ⟨B, hB, hc⟩)
      rw [hft_ne ℓ' hne]; exact hshr_a ℓ' B hB hc)
    (fun ℓ' q' hq' => by
      obtain ⟨hbor, hnoc, hft⟩ := hqt ℓ' q' hq'
      have hne : ℓ' ≠ ℓ := fun he => by
        subst he; exact hfreshLoan ((State.containsLoan_iff_five Ω_l ℓ').mpr (.inr (.inl hbor)))
      rw [hft_ne ℓ' hne]
      exact ⟨hbr_st ℓ' hbor, fun hc => hnoc (hcs_st ℓ' hc), hft⟩)
    (fun ℓ' hs => by
      apply hS ℓ'
      have h_abs_eq : Ω_r.abs = Ω_l.abs := rfl
      rw [h_abs_eq, hfold_fb] at hs
      dsimp only [FracMap.add] at hs ⊢
      by_cases h' : ℓ' = ℓ
      · subst h'; simp only [f_pool', beq_self_eq_true, ↓reduceIte] at hs
        cases f_pool ℓ' with
        | none => simpa using hs
        | some _ => cases optQpAdd (foldEnvFrac Ω_l.env fracsEnv ℓ') (foldAbsFrac Ω_l.abs fracsOut ℓ') <;> rfl
      · simpa [f_pool', h'] using hs)
    (fun ℓ' v_s hfs => by
      rw [hfind_st ℓ'] at hfs
      obtain ⟨u_pl, hv_s, hSℓ, hns, hm⟩ := hval ℓ' v_s hfs
      refine ⟨u_pl, hv_s, hSℓ, hns, ?_⟩
      exact (hm.congr_loanMap fun ℓ₀ hc₀ =>
        (hL'_fresh ℓ₀ (State.containsLoan_of_findSharedLoanVal? hfs hc₀)).symm).congr_env fun σ _ => (h_sym σ).symm)
    ((hagree.congr_env fun σ _ => (h_sym σ).symm).congr_state
      (fun ℓ' _ _ => hfind_st ℓ') (fun ℓ' _ => hfind_st ℓ'))
    (fun ℓ' ℓ_pl hLe => by
      obtain ⟨hcl, hnshr, hnmut, hLeq⟩ := hL_ext ℓ' ℓ_pl hLe
      have hne : ℓ' ≠ ℓ := fun he => hfreshLoan (he ▸ hcl)
      exact ⟨hcl_mono ℓ' hcl, fun hc => hnshr (hcs_st ℓ' hc), fun hc => hnmut (hclm_st ℓ' hne hc),
        (hL'_fresh ℓ' hcl).trans hLeq⟩)
    hS_ext hdag hedges (fun _ _ => by simp [SemEnv.getBack, h_backs])
      (fun B hB ℓ' hc => hL'_fresh ℓ' (.inr ⟨B, hB, hc⟩)) (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl)
      (symRawShrBagOf_perm hsb_perm).2) $$ Henv' Habs Hpool' Hsb
  isplitl []; · ipureintro; exact hwf_out
  isplitl [Hframe_out]; · iexact Hframe_out
  · iexact Hwp

end NestedGroupA2




