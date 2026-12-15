/-
Copyright (c) 2026 Aeneas-Unsafe Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LeanDev.LLBCSharp.IrisWP.StateRelSoundNestedLift
import LeanDev.LLBCSharp.IrisWP.ReborrowNestedLift

/-!
# Stage 1b `'static` `StateRelITree` Soundness (`StateRelSoundStatic`)

Proves nested frame/state soundness (`OwnStateNestedBaseFrameAt` + `NestedReorgBaseWF`
preservation) for the four `'static`-lifetime `StateRelITree` constructors:
1. `StateRelITree.dropStaticMut` (`stateRel_dropStaticMut_nested_sound`)
2. `StateRelITree.dropStaticLoanMut` (`stateRel_dropStaticLoanMut_nested_sound`)
3. `StateRelITree.dropStaticShr` (`stateRel_dropStaticShr_nested_sound`)
4. `StateRelITree.introEmptyAbs` (`stateRel_introEmptyAbs_nested_sound`)
-/

namespace LeanDev.LLBCSharp.IrisWP

open _root_.Iris _root_.Iris.Std _root_.Iris.Algebra _root_.Iris.BI
open _root_.Iris.ProofMode
open LeanDev.LLBC.Iris
open LeanDev.LLBCSharp

section StaticStateRelSound

variable {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
  {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]

/-! ## Section 1: Small Value & `optPointsToLoc` Helpers -/

omit [LLBC.Iris.LLBCGS hlc GF] Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem plainVal_aux_props {v : LLBCSharp.Val} (hp : v.isPlainVal = Bool.true) :
    v.hasNoBorrows = Bool.true ∧
    valHasNoLoanShr v = Bool.true ∧
    valAllSymBs v = [] ∧
    (∀ σ τ, valContainsSymBWithTy v σ τ = Bool.false) ∧
    (∀ ℓ, v.containsLoan ℓ = Bool.false) ∧
    (∀ ℓ, v.containsLoanMut ℓ = Bool.false) ∧
    (∀ ℓ, v.containsLoanShr ℓ = Bool.false) ∧
    (∀ ℓ, v.containsBorrowShrRes ℓ = Bool.false) := by
  refine ⟨?_, ?_, ?_, fun σ τ => ?_, fun ℓ => ?_, fun ℓ => ?_, fun ℓ => ?_, fun ℓ => ?_⟩ <;>
    induction v <;>
      simp_all [LLBCSharp.Val.isPlainVal, LLBCSharp.Val.hasNoBorrows, valHasNoLoanShr,
        valAllSymBs, valContainsSymBWithTy, LLBCSharp.Val.containsLoan,
        LLBCSharp.Val.containsLoanMut, LLBCSharp.Val.containsLoanShr,
        LLBCSharp.Val.containsBorrowShrRes]

omit [LLBC.Iris.LLBCGS hlc GF] Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem holeToValHole_notInShr {h : Hole}
    (hnotInBor : h.insideBorrowedValue = Bool.false) :
    (holeToValHole h).insideSharedValue = Bool.false := by
  induction h with
  | id _ | abs _ _ => rfl
  | step h' δ ih =>
    simp only [Hole.insideBorrowedValue, Bool.or_eq_false_iff] at hnotInBor
    cases δ <;> simp [holeToValHole, LLBCSharp.ValHole.insideSharedValue, ValStep.isBorrowed,
      ValStep.isShared, ih hnotInBor.2] at hnotInBor ⊢

omit [LLBC.Iris.LLBCGS hlc GF] Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem toLLBCValHole_notInShr {vh : LLBCSharp.ValHole}
    (hns : vh.insideSharedValue = Bool.false) :
    (toLLBCValHole vh).insideSharedValue = Bool.false := by
  induction vh with
  | here => rfl
  | step vh' δ ih =>
    simp only [LLBCSharp.ValHole.insideSharedValue, Bool.or_eq_false_iff] at hns
    cases δ <;> simp [toLLBCValHole, toLLBCValStep, LLBC.ValHole.insideSharedValue,
      LLBCSharp.ValStep.isShared, LLBC.ValStep.isShared, ih hns.2] at hns ⊢

omit [LLBC.Iris.LLBCGS hlc GF] Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem valContainsSymWithTy_of_update_to_bot {z z' : LLBCSharp.Val}
    {vh : LLBCSharp.ValHole} {τ_b : LLBCSharp.Ty} {σ : SymId} {τ : LLBCSharp.Ty}
    (hvu : z.update vh (.bot τ_b) = some z')
    (hc : valContainsSymWithTy z' σ τ = Bool.true) :
    valContainsSymWithTy z σ τ = Bool.true := by
  induction z generalizing vh z' with
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _
  | sym _ _ | symB _ _ | ignored _ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, _, rfl⟩
    · simp only [LLBCSharp.Val.update, Option.some.injEq] at hvu; subst hvu; cases hc
    · rw [LLBCSharp.Val.update_prepend] at hvu; cases δ <;> cases hvu
  | pair a b iha ihb =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
    · simp only [LLBCSharp.Val.update, Option.some.injEq] at hvu; subst hvu; cases hc
    · rw [LLBCSharp.Val.update_prepend] at hvu
      cases δ <;> simp only [Option.map_eq_some_iff] at hvu <;> try contradiction
      · obtain ⟨a', ha', rfl⟩ := hvu
        simp only [valContainsSymWithTy, Bool.or_eq_true] at hc ⊢
        exact hc.imp (iha ha') id
      · obtain ⟨b', hb', rfl⟩ := hvu
        simp only [valContainsSymWithTy, Bool.or_eq_true] at hc ⊢
        exact hc.imp id (ihb hb')
  | left a _ ih | right a _ ih | borrowMut _ a ih | loanShr _ a ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
    · simp only [LLBCSharp.Val.update, Option.some.injEq] at hvu; subst hvu; cases hc
    · rw [LLBCSharp.Val.update_prepend] at hvu
      cases δ <;> simp only [Option.map_eq_some_iff] at hvu <;> try contradiction
      obtain ⟨a', ha', rfl⟩ := hvu
      simpa [valContainsSymWithTy] using ih ha' (by simpa [valContainsSymWithTy] using hc)

omit [LLBC.Iris.LLBCGS hlc GF] Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem valContainsSymBWithTy_update_bot_eq {z z' u : LLBCSharp.Val}
    {vh : LLBCSharp.ValHole} {τ_b : LLBCSharp.Ty} {σ : SymId} {τ : LLBCSharp.Ty}
    (hvl : z.lookup vh = some u) (hvu : z.update vh (.bot τ_b) = some z')
    (hu : valContainsSymBWithTy u σ τ = Bool.false) :
    valContainsSymBWithTy z' σ τ = valContainsSymBWithTy z σ τ := by
  induction z generalizing vh z' with
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _
  | sym _ _ | symB _ _ | ignored _ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, _, rfl⟩
    · simp only [LLBCSharp.Val.lookup, LLBCSharp.Val.update, Option.some.injEq] at hvl hvu
      subst hvl; subst hvu; exact hu.symm
    · rw [LLBCSharp.Val.lookup_prepend] at hvl; cases δ <;> cases hvl
  | pair a b iha ihb =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
    · simp only [LLBCSharp.Val.lookup, LLBCSharp.Val.update, Option.some.injEq] at hvl hvu
      subst hvl; subst hvu; exact hu.symm
    · rw [LLBCSharp.Val.lookup_prepend] at hvl; rw [LLBCSharp.Val.update_prepend] at hvu
      cases δ <;> simp only [LLBCSharp.Val.lookup, Option.bind_some, Option.bind_none,
        Option.map_eq_some_iff] at hvl hvu <;> try contradiction
      · obtain ⟨a', ha', rfl⟩ := hvu; simp [valContainsSymBWithTy, iha hvl ha']
      · obtain ⟨b', hb', rfl⟩ := hvu; simp [valContainsSymBWithTy, ihb hvl hb']
  | left a _ ih | right a _ ih | borrowMut _ a ih | loanShr _ a ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
    · simp only [LLBCSharp.Val.lookup, LLBCSharp.Val.update, Option.some.injEq] at hvl hvu
      subst hvl; subst hvu; exact hu.symm
    · rw [LLBCSharp.Val.lookup_prepend] at hvl; rw [LLBCSharp.Val.update_prepend] at hvu
      cases δ <;> simp only [LLBCSharp.Val.lookup, Option.bind_some, Option.bind_none,
        Option.map_eq_some_iff] at hvl hvu <;> try contradiction
      obtain ⟨a', ha', rfl⟩ := hvu
      simpa [valContainsSymBWithTy] using ih hvl ha'

omit [LLBC.Iris.LLBCGS hlc GF] Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem val_containsLoanShr_of_update_bot_bwd {z z' : LLBCSharp.Val}
    {vh : LLBCSharp.ValHole} {τ_b : LLBCSharp.Ty} {ℓ : Loan}
    (hvu : z.update vh (.bot τ_b) = some z')
    (hc : z'.containsLoanShr ℓ = Bool.true) :
    z.containsLoanShr ℓ = Bool.true := by
  induction z generalizing vh z' with
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _
  | sym _ _ | symB _ _ | ignored _ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, _, rfl⟩
    · simp only [LLBCSharp.Val.update, Option.some.injEq] at hvu; subst hvu; cases hc
    · rw [LLBCSharp.Val.update_prepend] at hvu; cases δ <;> cases hvu
  | pair a b iha ihb =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
    · simp only [LLBCSharp.Val.update, Option.some.injEq] at hvu; subst hvu; cases hc
    · rw [LLBCSharp.Val.update_prepend] at hvu
      cases δ <;> simp only [Option.map_eq_some_iff] at hvu <;> try contradiction
      · obtain ⟨a', ha', rfl⟩ := hvu
        simp only [LLBCSharp.Val.containsLoanShr, Bool.or_eq_true] at hc ⊢
        exact hc.imp (iha ha') id
      · obtain ⟨b', hb', rfl⟩ := hvu
        simp only [LLBCSharp.Val.containsLoanShr, Bool.or_eq_true] at hc ⊢
        exact hc.imp id (ihb hb')
  | left a _ ih | right a _ ih | borrowMut _ a ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
    · simp only [LLBCSharp.Val.update, Option.some.injEq] at hvu; subst hvu; cases hc
    · rw [LLBCSharp.Val.update_prepend] at hvu
      cases δ <;> simp only [Option.map_eq_some_iff] at hvu <;> try contradiction
      obtain ⟨a', ha', rfl⟩ := hvu
      simpa [LLBCSharp.Val.containsLoanShr] using ih ha' (by simpa [LLBCSharp.Val.containsLoanShr] using hc)
  | loanShr ℓ' a ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
    · simp only [LLBCSharp.Val.update, Option.some.injEq] at hvu; subst hvu; cases hc
    · rw [LLBCSharp.Val.update_prepend] at hvu
      cases δ <;> simp only [Option.map_eq_some_iff] at hvu <;> try contradiction
      obtain ⟨a', ha', rfl⟩ := hvu
      simp only [LLBCSharp.Val.containsLoanShr, Bool.or_eq_true] at hc ⊢
      exact hc.imp id (ih ha')

omit [LLBC.Iris.LLBCGS hlc GF] Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem val_containsLoanMut_of_update_bot_bwd {z z' : LLBCSharp.Val}
    {vh : LLBCSharp.ValHole} {τ_b : LLBCSharp.Ty} {ℓ : Loan}
    (hvu : z.update vh (.bot τ_b) = some z')
    (hc : z'.containsLoanMut ℓ = Bool.true) :
    z.containsLoanMut ℓ = Bool.true := by
  induction z generalizing vh z' with
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _
  | sym _ _ | symB _ _ | ignored _ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, _, rfl⟩
    · simp only [LLBCSharp.Val.update, Option.some.injEq] at hvu; subst hvu; cases hc
    · rw [LLBCSharp.Val.update_prepend] at hvu; cases δ <;> cases hvu
  | pair a b iha ihb =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
    · simp only [LLBCSharp.Val.update, Option.some.injEq] at hvu; subst hvu; cases hc
    · rw [LLBCSharp.Val.update_prepend] at hvu
      cases δ <;> simp only [Option.map_eq_some_iff] at hvu <;> try contradiction
      · obtain ⟨a', ha', rfl⟩ := hvu
        simp only [LLBCSharp.Val.containsLoanMut, Bool.or_eq_true] at hc ⊢
        exact hc.imp (iha ha') id
      · obtain ⟨b', hb', rfl⟩ := hvu
        simp only [LLBCSharp.Val.containsLoanMut, Bool.or_eq_true] at hc ⊢
        exact hc.imp id (ihb hb')
  | left a _ ih | right a _ ih | borrowMut _ a ih | loanShr _ a ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
    · simp only [LLBCSharp.Val.update, Option.some.injEq] at hvu; subst hvu; cases hc
    · rw [LLBCSharp.Val.update_prepend] at hvu
      cases δ <;> simp only [Option.map_eq_some_iff] at hvu <;> try contradiction
      obtain ⟨a', ha', rfl⟩ := hvu
      simpa [LLBCSharp.Val.containsLoanMut] using ih ha' (by simpa [LLBCSharp.Val.containsLoanMut] using hc)

omit [LLBC.Iris.LLBCGS hlc GF] Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem val_containsBorrowShrRes_of_lookup_update_false {z z' u w : LLBCSharp.Val}
    {vh : LLBCSharp.ValHole} {ℓ : Loan}
    (hvl : z.lookup vh = some u) (hvu : z.update vh w = some z')
    (hu : u.containsBorrowShrRes ℓ = Bool.false) (hz : z.containsBorrowShrRes ℓ = Bool.true) :
    z'.containsBorrowShrRes ℓ = Bool.true := by
  induction z generalizing vh z' with
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _
  | sym _ _ | symB _ _ | ignored _ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, _, rfl⟩
    · simp only [LLBCSharp.Val.lookup, Option.some.injEq] at hvl; subst hvl; rw [hz] at hu; cases hu
    · rw [LLBCSharp.Val.lookup_prepend] at hvl; cases δ <;> cases hvl
  | pair a b iha ihb =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
    · simp only [LLBCSharp.Val.lookup, Option.some.injEq] at hvl; subst hvl; rw [hz] at hu; cases hu
    · rw [LLBCSharp.Val.lookup_prepend] at hvl; rw [LLBCSharp.Val.update_prepend] at hvu
      cases δ <;> simp only [LLBCSharp.Val.lookup, Option.bind_some, Option.bind_none,
        Option.map_eq_some_iff] at hvl hvu <;> try contradiction
      · obtain ⟨a', ha', rfl⟩ := hvu
        simp only [LLBCSharp.Val.containsBorrowShrRes, Bool.or_eq_true] at hz ⊢
        exact hz.imp (iha hvl ha') id
      · obtain ⟨b', hb', rfl⟩ := hvu
        simp only [LLBCSharp.Val.containsBorrowShrRes, Bool.or_eq_true] at hz ⊢
        exact hz.imp id (ihb hvl hb')
  | left a _ ih | right a _ ih | borrowMut _ a ih | loanShr _ a ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
    · simp only [LLBCSharp.Val.lookup, Option.some.injEq] at hvl; subst hvl; rw [hz] at hu; cases hu
    · rw [LLBCSharp.Val.lookup_prepend] at hvl; rw [LLBCSharp.Val.update_prepend] at hvu
      cases δ <;> simp only [LLBCSharp.Val.lookup, Option.bind_some, Option.bind_none,
        Option.map_eq_some_iff] at hvl hvu <;> try contradiction
      obtain ⟨a', ha', rfl⟩ := hvu
      simpa [LLBCSharp.Val.containsBorrowShrRes] using ih hvl ha' (by simpa [LLBCSharp.Val.containsBorrowShrRes] using hz)

omit [LLBC.Iris.LLBCGS hlc GF] Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem val_containsLoan_of_lookup_update_false {z z' u w : LLBCSharp.Val}
    {vh : LLBCSharp.ValHole} {ℓ : Loan}
    (hvl : z.lookup vh = some u) (hvu : z.update vh w = some z')
    (hu : u.containsLoan ℓ = Bool.false) (hz : z.containsLoan ℓ = Bool.true) :
    z'.containsLoan ℓ = Bool.true := by
  induction z generalizing vh z' with
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _
  | sym _ _ | symB _ _ | ignored _ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, _, rfl⟩
    · simp only [LLBCSharp.Val.lookup, Option.some.injEq] at hvl; subst hvl; rw [hz] at hu; cases hu
    · rw [LLBCSharp.Val.lookup_prepend] at hvl; cases δ <;> cases hvl
  | pair a b iha ihb =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
    · simp only [LLBCSharp.Val.lookup, Option.some.injEq] at hvl; subst hvl; rw [hz] at hu; cases hu
    · rw [LLBCSharp.Val.lookup_prepend] at hvl; rw [LLBCSharp.Val.update_prepend] at hvu
      cases δ <;> simp only [LLBCSharp.Val.lookup, Option.bind_some, Option.bind_none,
        Option.map_eq_some_iff] at hvl hvu <;> try contradiction
      · obtain ⟨a', ha', rfl⟩ := hvu
        simp only [LLBCSharp.Val.containsLoan, Bool.or_eq_true] at hz ⊢
        exact hz.imp (iha hvl ha') id
      · obtain ⟨b', hb', rfl⟩ := hvu
        simp only [LLBCSharp.Val.containsLoan, Bool.or_eq_true] at hz ⊢
        exact hz.imp id (ihb hvl hb')
  | left a _ ih | right a _ ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
    · simp only [LLBCSharp.Val.lookup, Option.some.injEq] at hvl; subst hvl; rw [hz] at hu; cases hu
    · rw [LLBCSharp.Val.lookup_prepend] at hvl; rw [LLBCSharp.Val.update_prepend] at hvu
      cases δ <;> simp only [LLBCSharp.Val.lookup, Option.bind_some, Option.bind_none,
        Option.map_eq_some_iff] at hvl hvu <;> try contradiction
      obtain ⟨a', ha', rfl⟩ := hvu
      simpa [LLBCSharp.Val.containsLoan] using ih hvl ha' (by simpa [LLBCSharp.Val.containsLoan] using hz)
  | borrowMut ℓ' a ih | loanShr ℓ' a ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
    · simp only [LLBCSharp.Val.lookup, Option.some.injEq] at hvl; subst hvl; rw [hz] at hu; cases hu
    · rw [LLBCSharp.Val.lookup_prepend] at hvl; rw [LLBCSharp.Val.update_prepend] at hvu
      cases δ <;> simp only [LLBCSharp.Val.lookup, Option.bind_some, Option.bind_none,
        Option.map_eq_some_iff] at hvl hvu <;> try contradiction
      obtain ⟨a', ha', rfl⟩ := hvu
      simp only [LLBCSharp.Val.containsLoan, Bool.or_eq_true] at hz ⊢
      exact hz.imp id (ih hvl ha')

omit [LLBC.Iris.LLBCGS hlc GF] Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem val_containsLoanMut_of_lookup_update_false {z z' u w : LLBCSharp.Val}
    {vh : LLBCSharp.ValHole} {ℓ : Loan}
    (hvl : z.lookup vh = some u) (hvu : z.update vh w = some z')
    (hu : u.containsLoanMut ℓ = Bool.false) (hz : z.containsLoanMut ℓ = Bool.true) :
    z'.containsLoanMut ℓ = Bool.true := by
  induction z generalizing vh z' with
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _
  | sym _ _ | symB _ _ | ignored _ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, _, rfl⟩
    · simp only [LLBCSharp.Val.lookup, Option.some.injEq] at hvl; subst hvl; rw [hz] at hu; cases hu
    · rw [LLBCSharp.Val.lookup_prepend] at hvl; cases δ <;> cases hvl
  | pair a b iha ihb =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
    · simp only [LLBCSharp.Val.lookup, Option.some.injEq] at hvl; subst hvl; rw [hz] at hu; cases hu
    · rw [LLBCSharp.Val.lookup_prepend] at hvl; rw [LLBCSharp.Val.update_prepend] at hvu
      cases δ <;> simp only [LLBCSharp.Val.lookup, Option.bind_some, Option.bind_none,
        Option.map_eq_some_iff] at hvl hvu <;> try contradiction
      · obtain ⟨a', ha', rfl⟩ := hvu
        simp only [LLBCSharp.Val.containsLoanMut, Bool.or_eq_true] at hz ⊢
        exact hz.imp (iha hvl ha') id
      · obtain ⟨b', hb', rfl⟩ := hvu
        simp only [LLBCSharp.Val.containsLoanMut, Bool.or_eq_true] at hz ⊢
        exact hz.imp id (ihb hvl hb')
  | left a _ ih | right a _ ih | borrowMut _ a ih | loanShr _ a ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
    · simp only [LLBCSharp.Val.lookup, Option.some.injEq] at hvl; subst hvl; rw [hz] at hu; cases hu
    · rw [LLBCSharp.Val.lookup_prepend] at hvl; rw [LLBCSharp.Val.update_prepend] at hvu
      cases δ <;> simp only [LLBCSharp.Val.lookup, Option.bind_some, Option.bind_none,
        Option.map_eq_some_iff] at hvl hvu <;> try contradiction
      obtain ⟨a', ha', rfl⟩ := hvu
      simpa [LLBCSharp.Val.containsLoanMut] using ih hvl ha' (by simpa [LLBCSharp.Val.containsLoanMut] using hz)

/-- Affinely drop a loan-free subvalue `u` at `vh` inside `optPointsToLoc γt loc? v_loc`
    and replace it in place with `.bot τ_llbc` (`u.sizeof = τ_llbc.sizeof`). -/
private theorem optPointsToLoc_drop_to_bot {γt : LLBC.ThreadId} {E : CoPset}
    (loc? : Option LLBC.Iris.RtLoc) {v_loc v_loc' u : LLBC.Val}
    {vh : LLBC.ValHole} {τ_llbc : LLBC.Ty}
    (hlook : v_loc.lookup vh = some u)
    (hloan : u.hasOuterLoan = Bool.false)
    (hupd : v_loc.update vh (.bot τ_llbc) = some v_loc')
    (hsz : u.sizeof = τ_llbc.sizeof)
    (hnotShr : vh.insideSharedValue = Bool.false) :
    ⊢@{IProp GF} optPointsToLoc γt loc? v_loc -∗
      LLBC.Iris.LUpd γt E (optPointsToLoc γt loc? v_loc') := by
  cases loc? with
  | none =>
    dsimp only [optPointsToLoc]
    iintro _; iapply LLBC.Iris.LUpd_intro; ipureintro; trivial
  | some loc =>
    dsimp only [optPointsToLoc]
    refine LLBC.Iris.LUpd_bupd ?_
    iintro Hth Hpt
    have hsz_loc' : v_loc'.sizeof = v_loc.sizeof :=
      LLBC.Val.update_sizeof_eq hlook hupd (by simp [LLBC.Val.sizeof, hsz])
    imod (LLBC.Iris.llbcThread_update_loc_bupd (P := emp) (Q := emp)
      (fun hll => LLBC.Val.update_isLLBC hll rfl hupd)
      (by
        unfold LLBC.Iris.locCells
        iintro ⟨Hsz, Hv⟩ _
        icases LLBC.Iris.ownValCellsOpt_lookup_acc vh hlook hnotShr $$ Hv with ⟨%a?, _, Hu, Hclose_v⟩
        imodintro
        isplitr []
        · rw [hsz_loc']; iframe Hsz
          cases a? with
          | none =>
            iapply Hclose_v $$ %(.bot τ_llbc) %v_loc' []
            · ipureintro; exact ⟨by simp [LLBC.Val.sizeof, hsz], hupd⟩
            · dsimp only [LLBC.Iris.ownValCellsOpt, LLBC.Iris.ownValCellsNoAddr]; ipureintro; trivial
          | some a =>
            dsimp only [LLBC.Iris.ownValCellsOpt]
            icases LLBC.Iris.valCells_split_concretizes hloan $$ Hu with ⟨⟨%vs, #Hvc, Hsl⟩, _⟩
            icases LLBC.Iris.HasValConcretizes.length_eq $$ Hvc with %hlen_u
            iapply Hclose_v $$ %(.bot τ_llbc) %v_loc' []
            · ipureintro; exact ⟨by simp [LLBC.Val.sizeof, hsz], hupd⟩
            · dsimp only [LLBC.Iris.ownValCellsOpt, LLBC.Iris.ownValCells]
              iexists vs; iframe Hsl; ipureintro; exact hlen_u.trans hsz
        · ipureintro; trivial)) $$ Hth Hpt [] with ⟨Hth', Hpt', -⟩
    · ipureintro; trivial
    imodintro; iframe Hth' Hpt'

private theorem extSymCtxPin_of_env_to_bot {S_sym_ext S_sym : SymCtx} {Ω Ω' : State}
    {h : Hole} {τ_b : LLBCSharp.Ty}
    (hpin : ExtSymCtxPin S_sym_ext S_sym Ω)
    (hnotInAbs : h.insideAbs = Bool.false)
    (hupd : Ω.update h (.bot τ_b) = some Ω') :
    ExtSymCtxPin S_sym_ext S_sym Ω' := by
  have habs : Ω'.abs = Ω.abs := State.update_abs_eq_of_not_insideAbs hnotInAbs hupd
  intro σ sr hs
  obtain ⟨⟨B, hB, τ, R, hp⟩, hnl, hnv, hss⟩ := hpin σ sr hs
  refine ⟨⟨B, habs ▸ hB, τ, R, hp⟩, fun C hC => hnl C (habs ▸ hC), fun hc => ?_, hss⟩
  rcases EnvStateITree.containsValsSym_of_update hupd hc with hbot | hΩ
  · cases hbot
  · exact hnv hΩ

/-! ## Section 2: `StateRelITree.dropStaticMut` Soundness -/

theorem stateRel_dropStaticMut_nested_sound {γt : LLBC.ThreadId} {M : CoPset}
    {bMap : LLBCSharp.Var → Option PL.BlockId} {qTargets : FracMap}
    {L_ext : Loan → Option LLBC.Loan} {S_ext : ShrCtx} {ctx : NestedResCtx GF}
    {Ω_l Ω_r : State} {ρ : SemEnv Eff} {h_bor : Hole} {ℓ : Loan} {v_plain : LLBCSharp.Val}
    {A : RegionAbs} {τ : LLBCSharp.Ty}
    (hwf : NestedReorgBaseWF Ω_l ρ)
    (hlook : Ω_l.lookup h_bor = some (.borrowMut ℓ v_plain))
    (hnotInBor : h_bor.insideBorrowedValue = Bool.false)
    (hnotInAbs : h_bor.insideAbs = Bool.false)
    (hplain : v_plain.isPlainVal = Bool.true)
    (hA : A ∈ Ω_l.abs)
    (hstatic : A.isStatic = Bool.true)
    (hloan : LLBCSharp.Val.loanMut ℓ τ ∈ A.vals)
    (hnoBor : τ.hasBorrows = Bool.false)
    (hnr : τ.noRawPtrRegions = Bool.true)
    (hupd : Ω_l.update h_bor (.bot (.refMut 0 v_plain.ty)) = some Ω_r)
    {S_sym_ext : SymCtx} :
    ⊢ OwnStateNestedBaseFrameAt (GF := GF) γt M bMap qTargets L_ext S_ext ctx Ω_l ρ S_sym_ext -∗
      LLBC.Iris.LUpd γt M iprop(⌜NestedReorgBaseWF Ω_r ρ⌝ ∗
        OwnStateNestedBaseFrameAt γt M bMap qTargets L_ext S_ext ctx Ω_r ρ S_sym_ext) := by
  obtain ⟨hp_nb, hp_nls, hp_sb, hp_sbt, hp_cl, _, _, hp_cbr⟩ := plainVal_aux_props hplain
  have hrel_step : StateRelITree (E := Eff) (R := Unit) Ω_l Ω_r
      (fun _ => LeanDev.ITree.ITree.ret ()) (fun _ => LeanDev.ITree.ITree.ret ()) :=
    .dropStaticMut hlook hnotInBor hnotInAbs hplain hA hstatic hloan hnoBor hnr hupd
  obtain ⟨id₀, v_r, v_r', _, hget, hvl, hvu, rfl⟩ := id_lookup_update_of_insideAbs_false hnotInAbs hlook hupd
  have hsym' : StateSymWT (Ω_l.set id₀ v_r') ρ := fun σ τ' hc => by
    apply hwf.symWT σ τ'
    rcases hc with ⟨id', w', hg', hwc⟩ | ⟨B, hB, w, hw, hwc⟩
    · by_cases hid' : id' = id₀
      · subst hid'; rw [State.set_self] at hg'; cases hg'
        exact .inl ⟨id', v_r, hget, valContainsSymWithTy_of_update_to_bot hvu hwc⟩
      · rw [State.set_ne _ _ hid'] at hg'; exact .inl ⟨id', w', hg', hwc⟩
    · exact .inr ⟨B, by simpa [State.set] using hB, w, hw, hwc⟩
  have hproj' : StateProjWF (Ω_l.set id₀ v_r') := by
    refine hwf.projWF.of_projs_preserved rfl
      (fun A' hA' => hwf.projWF.inSlotNodup A' (by simpa [State.set] using hA'))
      (fun A' hA' => hwf.projWF.outSlotNodup A' (by simpa [State.set] using hA'))
      (fun σ hm => by
        rcases mem_stateValSymBs_of_update hwf.wf.allUniqueAbs hupd hm with h₀ | hbot
        · exact h₀
        · simp [valAllSymBs] at hbot)
      (fun σ τ' => by
        have hveq := valContainsSymBWithTy_update_bot_eq hvl hvu
          (by simpa [valContainsSymBWithTy] using hp_sbt σ τ')
        constructor
        · rintro (⟨id', w', hg', hwc⟩ | hA')
          · by_cases hid' : id' = id₀
            · subst hid'; rw [State.set_self] at hg'; cases hg'
              exact .inl ⟨id', v_r, hget, hveq ▸ hwc⟩
            · rw [State.set_ne _ _ hid'] at hg'; exact .inl ⟨id', w', hg', hwc⟩
          · exact .inr hA'
        · rintro (⟨id', w', hg', hwc⟩ | hA')
          · by_cases hid' : id' = id₀
            · subst hid'; rw [hget] at hg'; cases hg'
              exact .inl ⟨id', v_r', State.set_self .., hveq.symm ▸ hwc⟩
            · exact .inl ⟨id', w', by rwa [State.set_ne _ _ hid'], hwc⟩
          · exact .inr hA')
  have hwf' : NestedReorgBaseWF (Ω_l.set id₀ v_r') ρ :=
    nestedReorgBaseWF_of_stateRel hwf hrel_step hsym' hproj'
      (hwf.waitsOnWF.of_update hupd)
      (dropStaticMut_preserves_pendingProjWF hlook hnotInAbs hplain hupd hwf.pendingProjWF)
      (by simpa [State.set] using hwf.absNoNestedRef)
  have hfind : ∀ ℓ', (Ω_l.set id₀ v_r').findSharedLoanVal? ℓ' = Ω_l.findSharedLoanVal? ℓ' :=
    dropStaticMut_findSharedLoanVal? hwf.wf.allUniqueAbs hwf.uniqueLoanShr hlook hnotInBor hplain hupd
  have hvh_ns := holeToValHole_notInShr hnotInBor
  iintro Hfr
  icases OwnStateNestedBaseFrameAt.destr $$ Hfr with
    ⟨%L, %S, %S_sym, %uMap, %fracsEnv, %loanFracsEnv, %fracsReq, %fracsOut,
      %f_pool, %ls_pool, %edges, %hExt, ⟨%hp, %hedges⟩, Henv, Habs, Hpool, Hsb⟩
  rcases hp with ⟨hnd, hsb_nd, hsb_dom, hproj_dom, hls, hcov, hpool_res, hshr_e, hshr_a,
    hqt, hS, hval, hagree, hL_ext, hS_ext, hdag⟩
  icases (BI.BigSepM.bigSepM_delete (M := LLBCSharp.StateF) hget).1 $$ Henv with ⟨Hid, Hrest⟩
  icases OwnIdEntry.lookup_acc hvl hvh_ns $$ Hid with
    ⟨%v_llbc, %hv_r, %u_llbc, %hu, %fb_u, %fb_ctx, %fl_u, %fl_ctx, %loc?,
      ⟨%hloc_eq, _, %hρ_r, %hvl_llbc, %hvl_hv, %hfb_id, %hfl_id, %hno_r⟩, Hpt, Hu, Hclose_id⟩
  ieval (dsimp only [OwnValLoanFrac]) at Hu
  icases Hu with ⟨%v_in_llbc, %hu_llbc_eq, Hvp⟩
  icases ((BI.and_intro .rfl (OwnValLoanFrac.frac_bor_eq_empty_of_hasNoBorrows hp_nb)).trans
    BI.persistent_and_sep_mp) $$ Hvp with ⟨Hvp, %hfb_u⟩
  icases (OwnValLoanFrac.frac_loan_eq_empty_of_valHasNoLoanShr hp_nls) $$ Hvp with %hfl_u
  let τ_bot := LLBCSharp.Ty.refMut 0 v_plain.ty
  have hu_no_loan : u_llbc.hasOuterLoan = Bool.false := by rw [hu_llbc_eq]; rfl
  have hsz_bot : u_llbc.sizeof = (toLLBCTy τ_bot).sizeof := by rw [hu_llbc_eq]; rfl
  have hupd_pair : v_r.update (holeToValHole h_bor) (.bot τ_bot) = some v_r' ∧
      (loc? = none → valHasNoBorrowMutAndLoans v_r' = Bool.true) :=
    ⟨hvu, fun hnone => valHasNoBorrowMutAndLoans_of_update (hno_r hnone) rfl hvu⟩
  ihave Hbot_f := OwnValLoanFrac.of_bot (GF := GF) (γt := γt) (L := L) (S := S) (ρ := ρ.vars) τ_bot hu (S_sym := S_sym)
  icases Hclose_id $$ %(.bot τ_bot) %(.bot (toLLBCTy τ_bot)) %hu %FracMap.empty %FracMap.empty %v_r' %hupd_pair Hbot_f with
    ⟨%v_llbc', %hv_r', ⟨%hvu_llbc, %hvu_hv⟩, Hre_id⟩
  have hhv_eq : hv_r' = hv_r :=
    (Option.some.inj ((dataValUpdate?_self hv_r (holeToValHole h_bor) hvl_hv).symm.trans hvu_hv)).symm
  imod (optPointsToLoc_drop_to_bot loc? hvl_llbc hu_no_loan hvu_llbc hsz_bot
    (toLLBCValHole_notInShr hvh_ns)) $$ Hpt with Hpt'
  have hρ_r' : v_r'.isBot = Bool.false → ρ.vars.lookup? (identKey id₀) = some hv_r' := fun hb => by
    have hvr_nb : v_r.isBot = Bool.false := by
      rcases Hole.ValHole.cases_head (holeToValHole h_bor) with hh | ⟨δ₀, _, hh⟩
      · rw [hh] at hvu; cases hvu; cases hb
      · rw [hh, LLBCSharp.Val.update_prepend] at hvu
        cases v_r with
        | bot _ => cases δ₀ <;> simp at hvu
        | _ => rfl
    rw [hhv_eq]; exact hρ_r hvr_nb
  ihave Hid' := Hre_id $$ Hpt' %hρ_r'
  have hfb_ctx_eq : FracMap.add FracMap.empty fb_ctx = fracsEnv id₀ := by
    rw [FracMap.empty_add, hfb_id, hfb_u, FracMap.empty_add]
  have hfl_ctx_eq : FracMap.add FracMap.empty fl_ctx = loanFracsEnv id₀ := by
    rw [FracMap.empty_add, hfl_id, hfl_u, FracMap.empty_add]
  ihave Hid'' : OwnIdEntry (GF := GF) γt L S S_sym ρ.vars uMap bMap fracsEnv loanFracsEnv id₀ v_r' $$ [Hid']
  · iapply (OwnIdEntry.congr_frac (by simp [hfb_ctx_eq]) (by simp [hfl_ctx_eq])) $$ Hid'
  have hfold_e : foldEnvFrac (Ω_l.set id₀ v_r').env fracsEnv = foldEnvFrac Ω_l.env fracsEnv := by
    have hfeq : (fun id' => if id' == id₀ then fracsEnv id₀ else fracsEnv id') = fracsEnv :=
      funext fun id' => by by_cases he : id' = id₀ <;> simp [he]
    have h1 := foldEnvFrac_set_of_some fracsEnv (fracsEnv id₀) hget (w := v_r')
    rw [hfeq] at h1; exact h1.trans (foldEnvFrac_delete fracsEnv hget).symm
  have hfold_l : foldEnvFrac (Ω_l.set id₀ v_r').env loanFracsEnv = foldEnvFrac Ω_l.env loanFracsEnv := by
    have hfeq : (fun id' => if id' == id₀ then loanFracsEnv id₀ else loanFracsEnv id') = loanFracsEnv :=
      funext fun id' => by by_cases he : id' = id₀ <;> simp [he]
    have h1 := foldEnvFrac_set_of_some loanFracsEnv (loanFracsEnv id₀) hget (w := v_r')
    rw [hfeq] at h1; exact h1.trans (foldEnvFrac_delete loanFracsEnv hget).symm
  have hcls_back : ∀ ℓ', (Ω_l.set id₀ v_r').containsLoanShr ℓ' → Ω_l.containsLoanShr ℓ' := by
    rintro ℓ' (⟨id', u', hg, hcs⟩ | ⟨B, hB, hcs⟩)
    · by_cases hid' : id' = id₀
      · subst hid'; rw [State.set_self] at hg; cases hg
        exact .inl ⟨id', v_r, hget, val_containsLoanShr_of_update_bot_bwd hvu hcs⟩
      · rw [State.set_ne _ _ hid'] at hg; exact .inl ⟨id', u', hg, hcs⟩
    · exact .inr ⟨B, by simpa [State.set] using hB, hcs⟩
  have hsb_v_perm : (valAllSymBs v_r').Perm (valAllSymBs v_r) := by
    have h := valAllSymBs_update_perm hvl hvu
    simpa [valAllSymBs, hp_sb] using h
  have hsb_perm : (stateValSymBs (Ω_l.set id₀ v_r')).Perm (stateValSymBs Ω_l) := by
    dsimp only [stateValSymBs, State.set]
    have h1 := stateEnvSymBs_insert_delete (env := Ω_l.env) (id := id₀) (w := v_r')
    have h2 := stateEnvSymBs_delete hget
    exact ((h1.trans (hsb_v_perm.append_right _)).trans h2.symm).append_right _
  have hℓ_has_lm : Ω_l.containsLoanMut ℓ :=
    .inr ⟨A, hA, List.any_eq_true.mpr ⟨.loanMut ℓ τ, hloan, by simp [LLBCSharp.Val.containsLoanMut]⟩⟩
  ihave Hsb' : symRawShrBagOf (GF := GF) γt S_sym (stateValSymBs (Ω_l.set id₀ v_r')) $$ [Hsb]
  · iapply (symRawShrBagOf_perm hsb_perm.symm) $$ Hsb
  iapply LLBC.Iris.LUpd_intro
  isplitl []; · ipureintro; exact hwf'
  unfold OwnStateNestedBaseFrameAt OwnStateNested
  iexists L, S, S_sym, uMap, fracsEnv, loanFracsEnv, fracsReq, fracsOut, f_pool, ls_pool
  isplitl []; · ipureintro; exact extSymCtxPin_of_env_to_bot hExt hnotInAbs hupd
  iexists edges
  isplitl []
  · ipureintro
    have habs_eq : (Ω_l.set id₀ v_r').abs = Ω_l.abs := rfl
    refine ⟨⟨hnd, hsb_perm.nodup_iff.mpr hsb_nd,
      fun σ hm => hsb_dom σ (hsb_perm.subset hm),
      hproj_dom, hls, hcov,
      fun ℓ' hc' => hpool_res ℓ' (hcls_back ℓ' hc'),
      ?_, ?_, ?_, ?_,
      fun ℓ' v_shr hf' => hval ℓ' v_shr ((hfind ℓ').symm.trans hf'),
      hagree.congr_state (fun ℓ' _ _ => hfind ℓ') (fun ℓ' _ => hfind ℓ'),
      ?_, hS_ext, hdag⟩, hedges⟩
    · intro ℓ' ⟨id', u', hg, hcs⟩
      rw [habs_eq, hfold_e, hfold_l]
      by_cases hid' : id' = id₀
      · subst hid'; rw [State.set_self] at hg; cases hg
        exact hshr_e ℓ' ⟨id', v_r, hget, val_containsLoanShr_of_update_bot_bwd hvu hcs⟩
      · rw [State.set_ne _ _ hid'] at hg; exact hshr_e ℓ' ⟨id', u', hg, hcs⟩
    · intro ℓ' B hB hcs
      rw [habs_eq, hfold_e]; exact hshr_a ℓ' B hB hcs
    · intro ℓ' q' hq
      obtain ⟨hbor_ℓ', hno_ℓ', hft_ℓ'⟩ := hqt ℓ' q' hq
      refine ⟨?_, fun hc' => hno_ℓ' (hcls_back ℓ' hc'), by rw [habs_eq, hfold_e]; exact hft_ℓ'⟩
      rcases hbor_ℓ' with ⟨id', u', hg, hc⟩ | ⟨B, hB, hc⟩
      · by_cases hid' : id' = id₀
        · subst hid'; rw [hget] at hg; cases hg
          exact .inl ⟨id', v_r', State.set_self ..,
            val_containsBorrowShrRes_of_lookup_update_false hvl hvu
              (by simpa [LLBCSharp.Val.containsBorrowShrRes] using hp_cbr ℓ') hc⟩
        · exact .inl ⟨id', u', by rwa [State.set_ne _ _ hid'], hc⟩
      · exact .inr ⟨B, hB, hc⟩
    · intro ℓ' hs; rw [habs_eq, hfold_e] at hs; exact hS ℓ' hs
    · intro ℓ' ℓ_pl hLe
      obtain ⟨hcl, hncs, hncm, hL_eq⟩ := hL_ext ℓ' ℓ_pl hLe
      have hne_ℓ : ℓ' ≠ ℓ := fun heq => hncm (heq ▸ hℓ_has_lm)
      refine ⟨?_, fun hc' => hncs (hcls_back ℓ' hc'), ?_, hL_eq⟩
      · rcases hcl with ⟨id', u', hg, hc⟩ | ⟨B, hB, hc⟩
        · by_cases hid' : id' = id₀
          · subst hid'; rw [hget] at hg; cases hg
            exact .inl ⟨id', v_r', State.set_self ..,
              val_containsLoan_of_lookup_update_false hvl hvu
                (by simp [LLBCSharp.Val.containsLoan, hp_cl ℓ']; intro h; exact hne_ℓ h) hc⟩
          · exact .inl ⟨id', u', by rwa [State.set_ne _ _ hid'], hc⟩
        · exact .inr ⟨B, hB, hc⟩
      · rintro (⟨id', u', hg, hcm⟩ | ⟨B, hB, hcm⟩)
        · by_cases hid' : id' = id₀
          · subst hid'; rw [State.set_self] at hg; cases hg
            exact hncm (.inl ⟨id', v_r, hget, val_containsLoanMut_of_update_bot_bwd hvu hcm⟩)
          · rw [State.set_ne _ _ hid'] at hg; exact hncm (.inl ⟨id', u', hg, hcm⟩)
        · exact hncm (.inr ⟨B, hB, hcm⟩)
  isplitl [Hid'' Hrest]
  · dsimp only [State.set]
    iapply (BI.BigSepM.bigSepM_insert_delete (M := LLBCSharp.StateF)).2
    iframe Hid'' Hrest
  · dsimp only [State.set]; iframe Habs Hpool Hsb'

/-! ## Section 3: `StateRelITree.dropStaticLoanMut` Soundness -/

theorem stateRel_dropStaticLoanMut_nested_sound {γt : LLBC.ThreadId} {M : CoPset}
    {bMap : LLBCSharp.Var → Option PL.BlockId} {qTargets : FracMap}
    {L_ext : Loan → Option LLBC.Loan} {S_ext : ShrCtx} {ctx : NestedResCtx GF}
    {Ω_l : State} {ρ : SemEnv Eff} {A : RegionAbs} {ℓ : Loan} {τ : LLBCSharp.Ty}
    {pre suf : List LLBCSharp.Val}
    (hwf : NestedReorgBaseWF Ω_l ρ)
    (hA : Ω_l.findAbs? A.absId = some A)
    (hstatic : A.isStatic = Bool.true)
    (hvals : A.vals = pre ++ [.loanMut ℓ τ] ++ suf)
    (hnoBor : ¬ Ω_l.containsBorrowMut ℓ)
    (hfreshLoan : (Ω_l.updateAbsVals A.absId (pre ++ suf)).FreshLoan ℓ)
    (huniq : Ω_l.UniqueAbsAt A.absId)
    {S_sym_ext : SymCtx} :
    OwnStateNestedBaseFrameAt (GF := GF) γt M bMap qTargets L_ext S_ext ctx Ω_l ρ S_sym_ext ⊢
      ⌜NestedReorgBaseWF (Ω_l.updateAbsVals A.absId (pre ++ suf)) ρ⌝ ∗
        OwnStateNestedBaseFrameAt γt M bMap qTargets L_ext S_ext ctx
          (Ω_l.updateAbsVals A.absId (pre ++ suf)) ρ S_sym_ext := by
  let Ω_r := Ω_l.updateAbsVals A.absId (pre ++ suf)
  let A' : RegionAbs := { A with vals := pre ++ suf }
  have hmemA := List.mem_of_find?_eq_some hA
  have hsub : ∀ w ∈ pre ++ suf, w ∈ A.vals := fun w hw => by
    rw [hvals]
    rcases List.mem_append.mp hw with hp | hs
    · exact List.mem_append_left _ (List.mem_append_left _ hp)
    · exact List.mem_append_right _ hs
  have hrel_step : StateRelITree (E := Eff) (R := Unit) Ω_l Ω_r
      (fun _ => LeanDev.ITree.ITree.ret ()) (fun _ => LeanDev.ITree.ITree.ret ()) :=
    .dropStaticLoanMut hA hstatic hvals hnoBor hfreshLoan huniq
  have hsym' : StateSymWT Ω_r ρ := fun σ τ' hc => by
    rcases hc with hE | ⟨B', hB', w, hw, hwc⟩
    · exact hwf.symWT σ τ' (.inl hE)
    · obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hB'
      by_cases he : (B.absId == A.absId) = Bool.true
      · simp only [he, ↓reduceIte] at hw
        have hBA := State.eq_of_findAbs?_of_uniqueAbsAt hA huniq hB he; subst hBA
        exact hwf.symWT σ τ' (.inr ⟨B, hB, w, hsub w hw, hwc⟩)
      · simp only [Bool.not_eq_true] at he; simp only [he, Bool.false_eq_true, ↓reduceIte] at hw
        exact hwf.symWT σ τ' (.inr ⟨B, hB, w, hw, hwc⟩)
  have hsb_eq : stateValSymBs Ω_r = stateValSymBs Ω_l := by
    dsimp only [stateValSymBs, Ω_r, State.updateAbsVals]
    congr 1
    have haux : ∀ (xs : List RegionAbs),
        (∀ B ∈ xs, (B.absId == A.absId) = Bool.true → B = A) →
        (xs.map fun B => if B.absId == A.absId then { B with vals := pre ++ suf } else B).flatMap
          (fun B => B.vals.flatMap valAllSymBs) =
        xs.flatMap (fun B => B.vals.flatMap valAllSymBs) := by
      intro xs hxs
      induction xs with
      | nil => rfl
      | cons B xs ih =>
        simp only [List.map_cons, List.flatMap_cons]
        rw [ih (fun C hC => hxs C (List.mem_cons_of_mem _ hC))]
        by_cases he : (B.absId == A.absId) = Bool.true
        · simp only [he, ↓reduceIte]
          rw [hxs B List.mem_cons_self he]
          simp [hvals, List.flatMap_append, valAllSymBs]
        · simp only [Bool.not_eq_true] at he; simp [he]
    exact haux Ω_l.abs fun B hB he => State.eq_of_findAbs?_of_uniqueAbsAt hA huniq hB he
  have hproj' : StateProjWF Ω_r := by
    refine hwf.projWF.of_projs_preserved
      (by
        simp only [Ω_r, State.updateAbsVals, List.map_map]
        refine List.map_congr_left fun B _ => ?_
        dsimp only [Function.comp_def]; split <;> rfl)
      (fun B' hB' => by
        obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hB'
        by_cases he : (B.absId == A.absId) = Bool.true
        · simp only [he, ↓reduceIte]
          have hBA := State.eq_of_findAbs?_of_uniqueAbsAt hA huniq hB he; subst hBA
          have hin_old := hwf.projWF.inSlotNodup B hB
          dsimp only [RegionAbs.inSlotData, RegionAbs.loansMutData] at hin_old ⊢
          have hsub_lm : ((pre ++ suf).flatMap LLBCSharp.Val.activeLoansMutData).Sublist
              (B.vals.flatMap LLBCSharp.Val.activeLoansMutData) := by
            simp only [hvals, List.append_assoc, List.singleton_append, List.flatMap_append, List.flatMap_cons]
            exact List.Sublist.append (List.Sublist.refl _) (List.sublist_append_right _ _)
          exact ((hsub_lm.map _).append (List.Sublist.refl _)).nodup hin_old
        · simp only [Bool.not_eq_true] at he; simp only [he, Bool.false_eq_true, ↓reduceIte]
          exact hwf.projWF.inSlotNodup B hB)
      (fun B' hB' => by
        obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hB'
        by_cases he : (B.absId == A.absId) = Bool.true
        · simp only [he, ↓reduceIte]
          have hBA := State.eq_of_findAbs?_of_uniqueAbsAt hA huniq hB he; subst hBA
          have hout_old := hwf.projWF.outSlotNodup B hB
          have hbm_eq : ({ B with vals := pre ++ suf } : RegionAbs).borrowsMutData = B.borrowsMutData := by
            have h0 : (LLBCSharp.Val.loanMut ℓ τ).activeBorrowsMutData = [] := rfl
            simp [RegionAbs.borrowsMutData, hvals, List.flatMap_append, h0]
          dsimp only [RegionAbs.outSlotData] at hout_old ⊢; rwa [hbm_eq]
        · simp only [Bool.not_eq_true] at he; simp only [he, Bool.false_eq_true, ↓reduceIte]
          exact hwf.projWF.outSlotNodup B hB)
      (fun σ hm => hsb_eq ▸ hm)
      (fun σ τ' => by
        constructor
        · rintro (hE | ⟨B', hB', w, hw, hwc⟩)
          · exact .inl hE
          · obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hB'
            by_cases he : (B.absId == A.absId) = Bool.true
            · simp only [he, ↓reduceIte] at hw
              have hBA := State.eq_of_findAbs?_of_uniqueAbsAt hA huniq hB he; subst hBA
              exact .inr ⟨B, hB, w, hsub w hw, hwc⟩
            · simp only [Bool.not_eq_true] at he; simp only [he, Bool.false_eq_true, ↓reduceIte] at hw
              exact .inr ⟨B, hB, w, hw, hwc⟩
        · rintro (hE | ⟨B, hB, w, hw, hwc⟩)
          · exact .inl hE
          · refine .inr ⟨_, List.mem_map.mpr ⟨B, hB, rfl⟩, w, ?_, hwc⟩
            by_cases he : (B.absId == A.absId) = Bool.true
            · simp only [he, ↓reduceIte]
              have hBA := State.eq_of_findAbs?_of_uniqueAbsAt hA huniq hB he; subst hBA
              rw [hvals] at hw
              rcases List.mem_append.mp hw with hpre | hs
              · rcases List.mem_append.mp hpre with hp | hmid
                · exact List.mem_append_left _ hp
                · rw [List.mem_singleton.mp hmid] at hwc; cases hwc
              · exact List.mem_append_right _ hs
            · simp only [Bool.not_eq_true] at he; simp only [he, Bool.false_eq_true, ↓reduceIte]; exact hw)
  have hwaits' : Ω_r.WaitsOnWF :=
    hwf.waitsOnWF.of_map_abs (fun B => by split <;> rfl) (fun B => by split <;> rfl)
  have hpend' : Ω_r.PendingProjWF :=
    dropStaticLoanMut_preserves_pendingProjWF hA hvals hfreshLoan huniq hwf.pendingProjWF
  have habs' := absNoNestedRef_updateAbsVals_lift hwf.absNoNestedRef A.absId (pre ++ suf)
    (fun w hw => hwf.absNoNestedRef A hmemA w (hsub w hw))
  have hwf' : NestedReorgBaseWF Ω_r ρ :=
    nestedReorgBaseWF_of_stateRel hwf hrel_step hsym' hproj' hwaits' hpend' habs'
  have hfind : ∀ ℓ', Ω_r.findSharedLoanVal? ℓ' = Ω_l.findSharedLoanVal? ℓ' :=
    dropStaticLoanMut_findSharedLoanVal? hwf.uniqueLoanShr hA hvals huniq
  have hcls_iff : ∀ ℓ', Ω_r.containsLoanShr ℓ' ↔ Ω_l.containsLoanShr ℓ' := fun ℓ' => by
    refine ⟨fun h => h.imp id fun ⟨B', hB', hc⟩ => ?_, fun h => h.imp id fun ⟨B, hB, hc⟩ => ?_⟩
    · obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hB'
      by_cases he : (B.absId == A.absId) = Bool.true
      · simp only [he, ↓reduceIte] at hc
        have hBA := State.eq_of_findAbs?_of_uniqueAbsAt hA huniq hB he; subst hBA
        obtain ⟨w, hw, hcw⟩ := List.any_eq_true.mp hc
        exact ⟨B, hB, List.any_eq_true.mpr ⟨w, hsub w hw, hcw⟩⟩
      · simp only [Bool.not_eq_true] at he; simp only [he, Bool.false_eq_true, ↓reduceIte] at hc
        exact ⟨B, hB, hc⟩
    · refine ⟨_, List.mem_map.mpr ⟨B, hB, rfl⟩, ?_⟩
      by_cases he : (B.absId == A.absId) = Bool.true
      · simp only [he, ↓reduceIte]
        have hBA := State.eq_of_findAbs?_of_uniqueAbsAt hA huniq hB he; subst hBA
        simpa [RegionAbs.containsLoanShr, hvals, List.any_append, LLBCSharp.Val.containsLoanShr] using hc
      · simp only [Bool.not_eq_true] at he; simp only [he, Bool.false_eq_true, ↓reduceIte]; exact hc
  have hcbr_iff : ∀ ℓ', Ω_r.containsBorrowShrRes ℓ' ↔ Ω_l.containsBorrowShrRes ℓ' := fun ℓ' => by
    refine ⟨fun h => h.imp id fun ⟨B', hB', hc⟩ => ?_, fun h => h.imp id fun ⟨B, hB, hc⟩ => ?_⟩
    · obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hB'
      by_cases he : (B.absId == A.absId) = Bool.true
      · simp only [he, ↓reduceIte] at hc
        have hBA := State.eq_of_findAbs?_of_uniqueAbsAt hA huniq hB he; subst hBA
        obtain ⟨w, hw, hcw⟩ := List.any_eq_true.mp hc
        exact ⟨B, hB, List.any_eq_true.mpr ⟨w, hsub w hw, hcw⟩⟩
      · simp only [Bool.not_eq_true] at he; simp only [he, Bool.false_eq_true, ↓reduceIte] at hc
        exact ⟨B, hB, hc⟩
    · refine ⟨_, List.mem_map.mpr ⟨B, hB, rfl⟩, ?_⟩
      by_cases he : (B.absId == A.absId) = Bool.true
      · simp only [he, ↓reduceIte]
        have hBA := State.eq_of_findAbs?_of_uniqueAbsAt hA huniq hB he; subst hBA
        simpa [RegionAbs.containsBorrowShrRes, hvals, List.any_append, LLBCSharp.Val.containsBorrowShrRes] using hc
      · simp only [Bool.not_eq_true] at he; simp only [he, Bool.false_eq_true, ↓reduceIte]; exact hc
  have hℓ_has_lm : Ω_l.containsLoanMut ℓ :=
    .inr ⟨A, hmemA, by simp [RegionAbs.containsLoanMut, hvals, List.any_append, LLBCSharp.Val.containsLoanMut]⟩
  iintro Hfr
  icases OwnStateNestedBaseFrameAt.destr $$ Hfr with
    ⟨%L, %S, %S_sym, %uMap, %fracsEnv, %loanFracsEnv, %fracsReq, %fracsOut,
      %f_pool, %ls_pool, %edges, %hExt, ⟨%hp, %hedges⟩, Henv, Habs, Hpool, Hsb⟩
  rcases hp with ⟨hnd, hsb_nd, hsb_dom, hproj_dom, hls, hcov, hpool_res, hshr_e, hshr_a,
    hqt, hS, hval, hagree, hL_ext, hS_ext, hdag⟩
  icases (OwnAbsListNested.focus_abs hnd hmemA).1 $$ Habs with ⟨HA, Hrest⟩
  ihave HA' : OwnAbsEntryNested (GF := GF) γt M L S S_sym ρ ctx (fracsReq A.absId) (fracsOut A.absId)
      A' (edgesExtraOuts edges A.absId) (edgesExtraIns edges A.absId)
      (edgesExtraShrOuts edges A.absId) (edgesExtraShrIns edges A.absId) $$ [HA]
  · dsimp only [OwnAbsEntryNested]
    have his' : A'.isStatic = Bool.true := hstatic
    rw [hstatic, his']
    simp only [↓reduceIte]
    icases HA with ⟨#Hag, %v_back, %hlk, %hq, %hf, %hwfA, %heo, %hei, %heso, %hesi⟩
    isplitl []
    · iapply (TriplesAddrAgree.mono fun _ _ _ ⟨z, hz, hT⟩ => ⟨z, hsub z hz, hT⟩) $$ Hag
    iexists v_back
    ipureintro
    obtain ⟨hpA, hwA, heA, hnA, hvA⟩ := (RegionAbs.staticWF_iff A).mp hwfA
    exact ⟨hlk, hq, hf,
      (RegionAbs.staticWF_iff A').mpr ⟨hpA, hwA, heA, hnA, fun v hv => hvA v (hsub v hv)⟩,
      heo, hei, heso, hesi⟩
  ihave Habs' := (OwnAbsListNested.updateAbsVals (vals' := pre ++ suf) hnd hmemA).2 $$ [HA' Hrest]
  · iframe HA' Hrest
  have hfold_out : foldAbsFrac Ω_r.abs fracsOut = foldAbsFrac Ω_l.abs fracsOut :=
    foldAbsFrac_updateAbsVals fracsOut A.absId (pre ++ suf)
  have hedges' : HandoffEdgesWF Ω_r edges := fun e he => by
    obtain ⟨⟨P, hP, hPid⟩, ⟨C, hC, hCid, hCw⟩⟩ := hedges e he
    exact ⟨⟨_, List.mem_map_of_mem hP, by split <;> exact hPid⟩,
      ⟨_, List.mem_map_of_mem hC, by split <;> exact hCid, by split <;> exact hCw⟩⟩
  have hExt' : ExtSymCtxPin S_sym_ext S_sym Ω_r := fun σ sr hs => by
    obtain ⟨⟨B, hB, τ₀, R₀, hp₀⟩, hnopl, hnv, hSs⟩ := hExt σ sr hs
    refine ⟨⟨_, List.mem_map_of_mem hB, τ₀, R₀, by split <;> exact hp₀⟩,
      fun C' hC' p hpc hpl => ?_, fun hc => ?_, hSs⟩
    · obtain ⟨C, hC, rfl⟩ := List.mem_map.mp hC'
      split at hpc <;> exact hnopl C hC p hpc hpl
    · rcases EnvStateITree.containsValsSym_updateAbsVals hc with ⟨w, hw, hcw⟩ | hΩ
      · exact hnv (.inr ⟨A, hmemA, List.any_eq_true.mpr ⟨w, hsub w hw, hcw⟩⟩)
      · exact hnv hΩ
  isplitl []; · ipureintro; exact hwf'
  unfold OwnStateNestedBaseFrameAt OwnStateNested
  iexists L, S, S_sym, uMap, fracsEnv, loanFracsEnv, fracsReq, fracsOut, f_pool, ls_pool
  isplitl []; · ipureintro; exact hExt'
  iexists edges
  isplitl []
  · ipureintro
    have henv_eq : Ω_r.env = Ω_l.env := rfl
    rw [hsb_eq]
    refine ⟨⟨hwf'.wf.allUniqueAbs, hsb_nd, hsb_dom,
      fun B' hB' p hp hnp => by
        obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hB'
        split at hp <;> exact hproj_dom B hB p hp hnp,
      hls, hcov,
      fun ℓ' hc' => hpool_res ℓ' ((hcls_iff ℓ').mp hc'),
      fun ℓ' hex => by rw [henv_eq, hfold_out]; exact hshr_e ℓ' hex,
      fun ℓ' B' hB' hcs => by
        rw [henv_eq, hfold_out]
        obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hB'
        by_cases he : (B.absId == A.absId) = Bool.true
        · simp only [he, ↓reduceIte] at hcs ⊢
          have hBA := State.eq_of_findAbs?_of_uniqueAbsAt hA huniq hB he; subst hBA
          obtain ⟨w, hw, hcw⟩ := List.any_eq_true.mp hcs
          exact hshr_a ℓ' B hB (List.any_eq_true.mpr ⟨w, hsub w hw, hcw⟩)
        · simp only [Bool.not_eq_true] at he; simp only [he, Bool.false_eq_true, ↓reduceIte] at hcs ⊢
          exact hshr_a ℓ' B hB hcs,
      fun ℓ' q' hq => by
        obtain ⟨hb, hn, hft⟩ := hqt ℓ' q' hq
        exact ⟨(hcbr_iff ℓ').mpr hb, fun hc => hn ((hcls_iff ℓ').mp hc), by rw [henv_eq, hfold_out]; exact hft⟩,
      fun ℓ' hs => by rw [henv_eq, hfold_out] at hs; exact hS ℓ' hs,
      fun ℓ' v_shr hf' => hval ℓ' v_shr ((hfind ℓ').symm.trans hf'),
      hagree.congr_state (fun ℓ' _ _ => hfind ℓ') (fun ℓ' _ => hfind ℓ'),
      fun ℓ' ℓ_pl hLe => by
        obtain ⟨hcl, hncs, hncm, hLeq⟩ := hL_ext ℓ' ℓ_pl hLe
        have hne_ℓ : ℓ' ≠ ℓ := fun heq => hncm (heq ▸ hℓ_has_lm)
        refine ⟨?_, fun hc => hncs ((hcls_iff ℓ').mp hc), ?_, hLeq⟩
        · rcases hcl with hE | ⟨B, hB, hc⟩
          · exact .inl hE
          · refine .inr ⟨_, List.mem_map.mpr ⟨B, hB, rfl⟩, ?_⟩
            by_cases he : (B.absId == A.absId) = Bool.true
            · simp only [he, ↓reduceIte]
              have hBA := State.eq_of_findAbs?_of_uniqueAbsAt hA huniq hB he; subst hBA
              simp only [RegionAbs.containsLoan, RegionAbs.containsValsLoan, hvals,
                List.any_append, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true,
                LLBCSharp.Val.containsLoan, beq_false_of_ne hne_ℓ] at hc ⊢
              rcases hc with ((h1 | h2) | h3)
              · exact .inl (.inl h1)
              · exact .inl (.inr h2)
              · exact .inr h3
            · simp only [Bool.not_eq_true] at he; simp only [he, Bool.false_eq_true, ↓reduceIte]; exact hc
        · rintro (hE | ⟨B', hB', hcm⟩)
          · exact hncm (.inl hE)
          · obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hB'
            by_cases he : (B.absId == A.absId) = Bool.true
            · simp only [he, ↓reduceIte] at hcm
              have hBA := State.eq_of_findAbs?_of_uniqueAbsAt hA huniq hB he; subst hBA
              obtain ⟨w, hw, hcw⟩ := List.any_eq_true.mp hcm
              exact hncm (.inr ⟨B, hB, List.any_eq_true.mpr ⟨w, hsub w hw, hcw⟩⟩)
            · simp only [Bool.not_eq_true] at he; simp only [he, Bool.false_eq_true, ↓reduceIte] at hcm
              exact hncm (.inr ⟨B, hB, hcm⟩),
      hS_ext,
      updateAbsVals_dag_lift (aid := A.absId) (vals' := pre ++ suf) hdag⟩, hedges'⟩
  rw [hsb_eq]
  dsimp only [Ω_r, State.updateAbsVals]
  iframe Henv Habs' Hpool Hsb

/-! ## Section 4: `StateRelITree.dropStaticShr` Soundness -/

theorem stateRel_dropStaticShr_nested_sound {γt : LLBC.ThreadId} {M : CoPset}
    {bMap : LLBCSharp.Var → Option PL.BlockId} {qTargets : FracMap}
    {L_ext : Loan → Option LLBC.Loan} {S_ext : ShrCtx} {ctx : NestedResCtx GF}
    {Ω_l Ω_r : State} {ρ : SemEnv Eff} {h : Hole} {ℓ_s : Loan} {τ : LLBCSharp.Ty}
    {A : RegionAbs}
    (hwf : NestedReorgBaseWF Ω_l ρ)
    (hlook : Ω_l.lookup h = some (.borrowShr ℓ_s τ))
    (hnotInBor : h.insideBorrowedValue = Bool.false)
    (hnotInAbs : h.insideAbs = Bool.false)
    (hA : A ∈ Ω_l.abs)
    (hstatic : A.isStatic = Bool.true)
    (hloan : A.containsLoanShr ℓ_s = Bool.true)
    (hupd : Ω_l.update h (.bot (.ref 0 τ)) = some Ω_r)
    {S_sym_ext : SymCtx} :
    ⊢ OwnStateNestedBaseFrameAt (GF := GF) γt M bMap qTargets L_ext S_ext ctx Ω_l ρ S_sym_ext -∗
      LLBC.Iris.LUpd γt M iprop(⌜NestedReorgBaseWF Ω_r ρ⌝ ∗
        OwnStateNestedBaseFrameAt γt M bMap qTargets L_ext S_ext ctx Ω_r ρ S_sym_ext) := by
  have hrel_step : StateRelITree (E := Eff) (R := Unit) Ω_l Ω_r
      (fun _ => LeanDev.ITree.ITree.ret ()) (fun _ => LeanDev.ITree.ITree.ret ()) :=
    .dropStaticShr hlook hnotInBor hnotInAbs hA hstatic hloan hupd
  obtain ⟨id₀, v_r, v_r', _, hget, hvl, hvu, rfl⟩ := id_lookup_update_of_insideAbs_false hnotInAbs hlook hupd
  have hsym' : StateSymWT (Ω_l.set id₀ v_r') ρ := fun σ τ' hc => by
    apply hwf.symWT σ τ'
    rcases hc with ⟨id', w', hg', hwc⟩ | ⟨B, hB, w, hw, hwc⟩
    · by_cases hid' : id' = id₀
      · subst hid'; rw [State.set_self] at hg'; cases hg'
        exact .inl ⟨id', v_r, hget, valContainsSymWithTy_of_update_to_bot hvu hwc⟩
      · rw [State.set_ne _ _ hid'] at hg'; exact .inl ⟨id', w', hg', hwc⟩
    · exact .inr ⟨B, by simpa [State.set] using hB, w, hw, hwc⟩
  have hproj' : StateProjWF (Ω_l.set id₀ v_r') :=
    hwf.projWF.preserves_endSharedReservedBorrow hwf.wf.allUniqueAbs hlook
      ⟨τ, .inl rfl⟩ hnotInAbs hupd
  have hpend' : (Ω_l.set id₀ v_r').PendingProjWF := {
    loan_ty := fun B hB => hwf.pendingProjWF.loan_ty B hB
    loan_borrow := fun B hB => hwf.pendingProjWF.loan_borrow B hB
    borrow_ty := fun B hB => hwf.pendingProjWF.borrow_ty B hB
    borrow_loan := fun B hB ℓ₀ τ₀ R₀ hp₀ => by
      rcases hwf.pendingProjWF.borrow_loan B hB ℓ₀ τ₀ R₀ hp₀ with ⟨id', w', hg', hcm⟩ | ⟨C, hC, hcm⟩
      · by_cases hid' : id' = id₀
        · subst hid'; rw [hget] at hg'; cases hg'
          exact .inl ⟨id', v_r', State.set_self ..,
            val_containsLoanMut_of_lookup_update_false hvl hvu rfl hcm⟩
        · exact .inl ⟨id', w', by rwa [State.set_ne _ _ hid'], hcm⟩
      · exact .inr ⟨C, hC, hcm⟩
  }
  have hwf' : NestedReorgBaseWF (Ω_l.set id₀ v_r') ρ :=
    nestedReorgBaseWF_of_stateRel hwf hrel_step hsym' hproj'
      (hwf.waitsOnWF.of_update hupd) hpend'
      (by simpa [State.set] using hwf.absNoNestedRef)
  have hfind : ∀ ℓ', (Ω_l.set id₀ v_r').findSharedLoanVal? ℓ' = Ω_l.findSharedLoanVal? ℓ' :=
    dropStaticShr_findSharedLoanVal? hwf.wf.allUniqueAbs hwf.uniqueLoanShr hlook hnotInBor hupd
  have hvh_ns := holeToValHole_notInShr hnotInBor
  have hℓ_has_shr : Ω_l.containsLoanShr ℓ_s := .inr ⟨A, hA, hloan⟩
  iintro Hfr
  icases OwnStateNestedBaseFrameAt.destr $$ Hfr with
    ⟨%L, %S, %S_sym, %uMap, %fracsEnv, %loanFracsEnv, %fracsReq, %fracsOut,
      %f_pool, %ls_pool, %edges, %hExt, ⟨%hp, %hedges⟩, Henv, Habs, Hpool, Hsb⟩
  rcases hp with ⟨hnd, hsb_nd, hsb_dom, hproj_dom, hls, hcov, hpool_res, hshr_e, hshr_a,
    hqt, hS, hval, hagree, hL_ext, hS_ext, hdag⟩
  icases (BI.BigSepM.bigSepM_delete (M := LLBCSharp.StateF) hget).1 $$ Henv with ⟨Hid, Hrest⟩
  icases OwnIdEntry.lookup_acc hvl hvh_ns $$ Hid with
    ⟨%v_llbc, %hv_r, %u_llbc, %hu, %fb_u, %fb_ctx, %fl_u, %fl_ctx, %loc?,
      ⟨%hloc_eq, _, %hρ_r, %hvl_llbc, %hvl_hv, %hfb_id, %hfl_id, %hno_r⟩, Hpt, Hu, Hclose_id⟩
  ieval (dsimp only [OwnValLoanFrac]) at Hu
  icases Hu with ⟨%q, %a_pl, %u_pl, %hv_s, ⟨%hu_llbc_eq, %hSℓ, _, %hfb_u, %hfl_u⟩, Hshr, #Haddr⟩
  ihave Htok : optShrTok (GF := GF) γt L S ℓ_s (some q.toShrFrac) $$ [Hshr Haddr]
  · dsimp only [optShrTok]; iexists a_pl, u_pl, hv_s; iframe Hshr Haddr; ipureintro; exact hSℓ
  let τ_bot := LLBCSharp.Ty.ref 0 τ
  have hu_no_loan : u_llbc.hasOuterLoan = Bool.false := by rw [hu_llbc_eq]; rfl
  have hsz_bot : u_llbc.sizeof = (toLLBCTy τ_bot).sizeof := by rw [hu_llbc_eq]; rfl
  have hupd_pair : v_r.update (holeToValHole h) (.bot τ_bot) = some v_r' ∧
      (loc? = none → valHasNoBorrowMutAndLoans v_r' = Bool.true) :=
    ⟨hvu, fun hnone => valHasNoBorrowMutAndLoans_of_update (hno_r hnone) rfl hvu⟩
  ihave Hbot_f := OwnValLoanFrac.of_bot (GF := GF) (γt := γt) (L := L) (S := S) (ρ := ρ.vars) τ_bot hu (S_sym := S_sym)
  icases Hclose_id $$ %(.bot τ_bot) %(.bot (toLLBCTy τ_bot)) %hu %FracMap.empty %FracMap.empty %v_r' %hupd_pair Hbot_f with
    ⟨%v_llbc', %hv_r', ⟨%hvu_llbc, %hvu_hv⟩, Hre_id⟩
  have hhv_eq : hv_r' = hv_r :=
    (Option.some.inj ((dataValUpdate?_self hv_r (holeToValHole h) hvl_hv).symm.trans hvu_hv)).symm
  imod (optPointsToLoc_drop_to_bot loc? hvl_llbc hu_no_loan hvu_llbc hsz_bot
    (toLLBCValHole_notInShr hvh_ns)) $$ Hpt with Hpt'
  have hρ_r' : v_r'.isBot = Bool.false → ρ.vars.lookup? (identKey id₀) = some hv_r' := fun hb => by
    have hvr_nb : v_r.isBot = Bool.false := by
      rcases Hole.ValHole.cases_head (holeToValHole h) with hh | ⟨δ₀, _, hh⟩
      · rw [hh] at hvu; cases hvu; cases hb
      · rw [hh, LLBCSharp.Val.update_prepend] at hvu
        cases v_r with
        | bot _ => cases δ₀ <;> simp at hvu
        | _ => rfl
    rw [hhv_eq]; exact hρ_r hvr_nb
  ihave Hid' := Hre_id $$ Hpt' %hρ_r'
  have hfl_ctx_eq : FracMap.add FracMap.empty fl_ctx = loanFracsEnv id₀ := by
    rw [FracMap.empty_add, hfl_id, hfl_u, FracMap.empty_add]
  ihave Hid'' : OwnIdEntry (GF := GF) γt L S S_sym ρ.vars uMap bMap
      (fun id' => if id' == id₀ then fb_ctx else fracsEnv id') loanFracsEnv id₀ v_r' $$ [Hid']
  · iapply (OwnIdEntry.congr_frac (by simp [FracMap.empty_add]) (by simp [hfl_ctx_eq])) $$ Hid'
  ihave Hpool' := shrTokBag_deposit_single γt L S ℓ_s q.toShrFrac hls hcov $$ [Htok Hpool]
  · iframe Htok Hpool
  let f_pool' := FracMap.add (FracMap.single ℓ_s q.toShrFrac) f_pool
  let ls_pool' := if ℓ_s ∈ ls_pool then ls_pool else ℓ_s :: ls_pool
  have hnd_ls' : ls_pool'.Nodup := by
    by_cases hmem : ℓ_s ∈ ls_pool <;> simp [ls_pool', hmem, hls]
  have hcov' : ∀ ℓ', (f_pool' ℓ').isSome = Bool.true → ℓ' ∈ ls_pool' := by
    intro ℓ' hs
    simp only [f_pool', FracMap.isSome_add, FracMap.isSome_single, Bool.or_eq_true, beq_iff_eq] at hs
    by_cases hmem : ℓ_s ∈ ls_pool <;> simp only [ls_pool', hmem, ↓reduceIte]
    · rcases hs with rfl | h'; exact hmem; exact hcov ℓ' h'
    · rcases hs with rfl | h'; exact List.mem_cons_self; exact List.mem_cons_of_mem _ (hcov ℓ' h')
  have htotal :
      FracMap.add f_pool' (FracMap.add (foldEnvFrac (Ω_l.set id₀ v_r').env
        (fun id' => if id' == id₀ then fb_ctx else fracsEnv id'))
        (foldAbsFrac (Ω_l.set id₀ v_r').abs fracsOut)) =
      FracMap.add f_pool (FracMap.add (foldEnvFrac Ω_l.env fracsEnv)
        (foldAbsFrac Ω_l.abs fracsOut)) := by
    dsimp only [f_pool', State.set_abs]
    rw [FracMap.add_comm (FracMap.single ℓ_s q.toShrFrac) f_pool, ← hfb_u]
    exact fracTotal_move_id_to_pool hget hfb_id
  have hfold_l : foldEnvFrac (Ω_l.set id₀ v_r').env loanFracsEnv = foldEnvFrac Ω_l.env loanFracsEnv := by
    have hfeq : (fun id' => if id' == id₀ then loanFracsEnv id₀ else loanFracsEnv id') = loanFracsEnv :=
      funext fun id' => by by_cases he : id' = id₀ <;> simp [he]
    have h1 := foldEnvFrac_set_of_some loanFracsEnv (loanFracsEnv id₀) hget (w := v_r')
    rw [hfeq] at h1; exact h1.trans (foldEnvFrac_delete loanFracsEnv hget).symm
  have hcls_back : ∀ ℓ', (Ω_l.set id₀ v_r').containsLoanShr ℓ' → Ω_l.containsLoanShr ℓ' := by
    rintro ℓ' (⟨id', u', hg, hcs⟩ | ⟨B, hB, hcs⟩)
    · by_cases hid' : id' = id₀
      · subst hid'; rw [State.set_self] at hg; cases hg
        exact .inl ⟨id', v_r, hget, val_containsLoanShr_of_update_bot_bwd hvu hcs⟩
      · rw [State.set_ne _ _ hid'] at hg; exact .inl ⟨id', u', hg, hcs⟩
    · exact .inr ⟨B, by simpa [State.set] using hB, hcs⟩
  have hsb_v_perm : (valAllSymBs v_r').Perm (valAllSymBs v_r) := by
    have h := valAllSymBs_update_perm hvl hvu
    simpa [valAllSymBs] using h
  have hsb_perm : (stateValSymBs (Ω_l.set id₀ v_r')).Perm (stateValSymBs Ω_l) := by
    dsimp only [stateValSymBs, State.set]
    have h1 := stateEnvSymBs_insert_delete (env := Ω_l.env) (id := id₀) (w := v_r')
    have h2 := stateEnvSymBs_delete hget
    exact ((h1.trans (hsb_v_perm.append_right _)).trans h2.symm).append_right _
  ihave Hsb' : symRawShrBagOf (GF := GF) γt S_sym (stateValSymBs (Ω_l.set id₀ v_r')) $$ [Hsb]
  · iapply (symRawShrBagOf_perm hsb_perm.symm) $$ Hsb
  iapply LLBC.Iris.LUpd_intro
  isplitl []; · ipureintro; exact hwf'
  unfold OwnStateNestedBaseFrameAt OwnStateNested
  iexists L, S, S_sym, uMap, (fun id' => if id' == id₀ then fb_ctx else fracsEnv id'), loanFracsEnv,
    fracsReq, fracsOut, f_pool', ls_pool'
  isplitl []; · ipureintro; exact extSymCtxPin_of_env_to_bot hExt hnotInAbs hupd
  iexists edges
  isplitl []
  · ipureintro
    refine ⟨⟨hnd, hsb_perm.nodup_iff.mpr hsb_nd,
      fun σ hm => hsb_dom σ (hsb_perm.subset hm),
      hproj_dom, hnd_ls', hcov',
      fun ℓ' hc' => optFracIsPos_add_right (hpool_res ℓ' (hcls_back ℓ' hc')),
      ?_, ?_, ?_, ?_,
      fun ℓ' v_shr hf' => hval ℓ' v_shr ((hfind ℓ').symm.trans hf'),
      hagree.congr_state (fun ℓ' _ _ => hfind ℓ') (fun ℓ' _ => hfind ℓ'),
      ?_, hS_ext, hdag⟩, hedges⟩
    · intro ℓ' ⟨id', u', hg, hcs⟩
      rw [htotal, hfold_l]
      by_cases hid' : id' = id₀
      · subst hid'; rw [State.set_self] at hg; cases hg
        exact hshr_e ℓ' ⟨id', v_r, hget, val_containsLoanShr_of_update_bot_bwd hvu hcs⟩
      · rw [State.set_ne _ _ hid'] at hg; exact hshr_e ℓ' ⟨id', u', hg, hcs⟩
    · intro ℓ' B hB hcs
      rw [htotal]; exact hshr_a ℓ' B hB hcs
    · intro ℓ' q' hq
      obtain ⟨hbor_ℓ', hno_ℓ', hft_ℓ'⟩ := hqt ℓ' q' hq
      have hne_ℓ : ℓ' ≠ ℓ_s := fun heq => hno_ℓ' (heq ▸ hℓ_has_shr)
      refine ⟨?_, fun hc' => hno_ℓ' (hcls_back ℓ' hc'), by rw [htotal]; exact hft_ℓ'⟩
      rcases hbor_ℓ' with ⟨id', u', hg, hc⟩ | ⟨B, hB, hc⟩
      · by_cases hid' : id' = id₀
        · subst hid'; rw [hget] at hg; cases hg
          exact .inl ⟨id', v_r', State.set_self ..,
            val_containsBorrowShrRes_of_lookup_update_false hvl hvu
              (by simp [LLBCSharp.Val.containsBorrowShrRes]; intro h; exact hne_ℓ h) hc⟩
        · exact .inl ⟨id', u', by rwa [State.set_ne _ _ hid'], hc⟩
      · exact .inr ⟨B, hB, hc⟩
    · intro ℓ' hs; rw [htotal] at hs; exact hS ℓ' hs
    · intro ℓ' ℓ_pl hLe
      obtain ⟨hcl, hncs, hncm, hL_eq⟩ := hL_ext ℓ' ℓ_pl hLe
      have hne_ℓ : ℓ' ≠ ℓ_s := fun heq => hncs (heq ▸ hℓ_has_shr)
      refine ⟨?_, fun hc' => hncs (hcls_back ℓ' hc'), ?_, hL_eq⟩
      · rcases hcl with ⟨id', u', hg, hc⟩ | ⟨B, hB, hc⟩
        · by_cases hid' : id' = id₀
          · subst hid'; rw [hget] at hg; cases hg
            exact .inl ⟨id', v_r', State.set_self ..,
              val_containsLoan_of_lookup_update_false hvl hvu
                (by simp [LLBCSharp.Val.containsLoan]; intro h; exact hne_ℓ h) hc⟩
          · exact .inl ⟨id', u', by rwa [State.set_ne _ _ hid'], hc⟩
        · exact .inr ⟨B, hB, hc⟩
      · rintro (⟨id', u', hg, hcm⟩ | ⟨B, hB, hcm⟩)
        · by_cases hid' : id' = id₀
          · subst hid'; rw [State.set_self] at hg; cases hg
            exact hncm (.inl ⟨id', v_r, hget, val_containsLoanMut_of_update_bot_bwd hvu hcm⟩)
          · rw [State.set_ne _ _ hid'] at hg; exact hncm (.inl ⟨id', u', hg, hcm⟩)
        · exact hncm (.inr ⟨B, hB, hcm⟩)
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
  · dsimp only [State.set]; iframe Habs Hpool' Hsb'

/-! ## Section 5: `StateRelITree.introEmptyAbs` Soundness -/

private theorem empty_ownAbsEntryNested {γt : LLBC.ThreadId} {M : CoPset}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx} {ρ' : SemEnv Eff}
    {ctx' : NestedResCtx GF} {absId : AbsId} {regions : List RegionVar}
    (hback : ρ'.getBack absId = some (fun _ => LeanDev.ITree.ITree.ret []))
    (hcons : ctx'.consumers absId = []) :
    let A_new : RegionAbs := { absId := absId, regions := regions, vals := [] };
    ⊢@{IProp GF} OwnAbsEntryNested γt M L S S_sym ρ' ctx' FracMap.empty FracMap.empty A_new := by
  intro A_new
  ihave #Hag : TriplesAddrAgree (GF := GF) L S (NestedShrTriple A_new.vals) $$ []
  · iapply TriplesAddrAgree.of_empty
    rintro _ _ _ ⟨_, hz, _⟩; cases hz
  cases hs : A_new.isStatic
  · iapply (OwnAbsEntryNested.of_ownAbsEntry (A := A_new) rfl
      (fun _ h => nomatch h) (fun _ h => nomatch h) (fun _ h => nomatch h) hcons hs)
    dsimp only [OwnAbsEntry, InterpAbs]
    isplitl []; · iexact Hag
    iexists (fun _ => LeanDev.ITree.ITree.ret []), [], iprop(emp), iprop(emp)
    isplitl []
    · ipureintro; exact ⟨hback, fun _ h => by simp [FracMap.empty] at h⟩
    isplitl []; · dsimp only [rawShrTokBag]; ipureintro; trivial
    isplitl []; · ipureintro; trivial
    isplitl []; · ipureintro; trivial
    isplitl []; · ipureintro; intro _; rfl
    isplit
    · iintro _ %ls_in ⟨%hnd_in, _⟩ _ _ _ _
      imodintro; iexists ls_in
      isplitl []; · ipureintro; exact ⟨hnd_in, fun _ h => by simp [FracMap.empty] at h⟩
      isplitl []
      · iapply shrTokBag_empty
      · dsimp only [A_new, absProjShrOutputs]; ipureintro; trivial
    · iintro %allIns %Φ_panic %Ψ %ls_in ⟨%hlen, %hnd_in, _⟩ Hwp _ _ _ _ _ _ _
      irevert Hwp
      dsimp only [LeanDev.ITree.Iris.wpMWithFail]
      rw [LeanDev.ITree.Iris.wpWithFail_ret]
      iintro Hwp; imod Hwp with HΨ; imodintro
      iexists [], ls_in
      isplitl []; · ipureintro; exact ⟨rfl, hnd_in, fun _ h => by simp [FracMap.empty] at h⟩
      iframe HΨ
      isplitl []; · simp only [A_new, regionAbsBorrowMutTys, List.flatMap_nil, List.take_nil, absMutBorrowOutputs]; ipureintro; trivial
      isplitl []; · simp only [A_new, List.drop_nil, absProjMutOutputs]; ipureintro; trivial
      isplitl []; · iapply shrTokBag_empty
      · dsimp only [A_new, absProjShrOutputs]; ipureintro; trivial
  · iapply (OwnAbsEntryNested.of_static (q_req := FracMap.empty) (f_out := FracMap.empty)
      hs hback (fun _ => rfl) (fun _ => rfl)
      ((RegionAbs.staticWF_iff A_new).mpr ⟨rfl, rfl, rfl, rfl, fun _ h => nomatch h⟩)) $$ Hag

theorem stateRel_introEmptyAbs_nested_sound {γt : LLBC.ThreadId} {M : CoPset}
    {bMap : LLBCSharp.Var → Option PL.BlockId} {qTargets : FracMap}
    {L_ext : Loan → Option LLBC.Loan} {S_ext : ShrCtx} {ctx : NestedResCtx GF}
    {Ω_l : State} {ρ : SemEnv Eff} {absId : AbsId} {regions : List RegionVar}
    (hwf : NestedReorgBaseWF Ω_l ρ)
    (hfresh : Ω_l.FreshAbsId absId)
    (hstaticReg : (!regions.contains staticRegion || regions == [staticRegion]) = Bool.true)
    {S_sym_ext : SymCtx} :
    let A_new : RegionAbs := { absId := absId, regions := regions, vals := [] }
    let ρ' := ρ.setBack absId (fun _ => LeanDev.ITree.ITree.ret [])
    OwnStateNestedBaseFrameAt (GF := GF) γt M bMap qTargets L_ext S_ext ctx Ω_l ρ S_sym_ext ⊢
      ⌜NestedReorgBaseWF (Ω_l.pushAbs A_new) ρ'⌝ ∗
        OwnStateNestedBaseFrameAt γt M bMap qTargets L_ext S_ext (rbFreshCtx ctx absId)
          (Ω_l.pushAbs A_new) ρ' S_sym_ext := by
  intro A_new ρ'
  let ctx' := rbFreshCtx ctx absId
  let Ω_r := Ω_l.pushAbs A_new
  have hrel_step : StateRelITree (E := Eff) (R := Unit) Ω_l Ω_r
      (fun _ => LeanDev.ITree.ITree.ret ()) (fun _ => LeanDev.ITree.ITree.ret ()) :=
    .introEmptyAbs hfresh hstaticReg
  have hsym' : StateSymWT Ω_r ρ' := fun σ τ' hc => by
    rcases hc with hE | ⟨B, hB, w, hw, hwc⟩
    · exact hwf.symWT σ τ' (.inl hE)
    · rcases List.mem_append.mp hB with hB₀ | hBn
      · exact hwf.symWT σ τ' (.inr ⟨B, hB₀, w, hw, hwc⟩)
      · rw [List.mem_singleton.mp hBn] at hw; cases hw
  have hproj' : StateProjWF Ω_r :=
    hwf.projWF.pushAbs_empty_projs rfl List.nodup_nil List.nodup_nil (fun _ h => nomatch h)
  have hwaits' : Ω_r.WaitsOnWF := {
    irrefl := fun B hB => by
      rcases List.mem_append.mp hB with hB₀ | hBn
      · exact hwf.waitsOnWF.irrefl B hB₀
      · rw [List.mem_singleton.mp hBn]; intro h; cases h
    nodup := fun B hB => by
      rcases List.mem_append.mp hB with hB₀ | hBn
      · exact hwf.waitsOnWF.nodup B hB₀
      · rw [List.mem_singleton.mp hBn]; exact List.nodup_nil
    targets_exist := fun B hB w hw => by
      rcases List.mem_append.mp hB with hB₀ | hBn
      · obtain ⟨T, hT, hTid⟩ := hwf.waitsOnWF.targets_exist B hB₀ w hw
        exact ⟨T, List.mem_append_left _ hT, hTid⟩
      · rw [List.mem_singleton.mp hBn] at hw; cases hw
    acyclic := by
      obtain ⟨rank, hrank⟩ := hwf.waitsOnWF.acyclic
      refine ⟨rank, fun B hB w hw => ?_⟩
      rcases List.mem_append.mp hB with hB₀ | hBn
      · exact hrank B hB₀ w hw
      · rw [List.mem_singleton.mp hBn] at hw; cases hw
  }
  have hpend' : Ω_r.PendingProjWF := {
    loan_ty := fun B hB ℓ τ R hp => by
      rcases List.mem_append.mp hB with hB₀ | hBn
      · exact hwf.pendingProjWF.loan_ty B hB₀ ℓ τ R hp
      · rw [List.mem_singleton.mp hBn] at hp; cases hp
    loan_borrow := fun B hB ℓ τ R hp => by
      rcases List.mem_append.mp hB with hB₀ | hBn
      · obtain ⟨C, hC, hbm, hCw⟩ := hwf.pendingProjWF.loan_borrow B hB₀ ℓ τ R hp
        exact ⟨C, List.mem_append_left _ hC, hbm, hCw⟩
      · rw [List.mem_singleton.mp hBn] at hp; cases hp
    borrow_ty := fun B hB ℓ τ R hp => by
      rcases List.mem_append.mp hB with hB₀ | hBn
      · exact hwf.pendingProjWF.borrow_ty B hB₀ ℓ τ R hp
      · rw [List.mem_singleton.mp hBn] at hp; cases hp
    borrow_loan := fun B hB ℓ τ R hp => by
      rcases List.mem_append.mp hB with hB₀ | hBn
      · rcases hwf.pendingProjWF.borrow_loan B hB₀ ℓ τ R hp with hE | ⟨C, hC, hcm⟩
        · exact .inl hE
        · exact .inr ⟨C, List.mem_append_left _ hC, hcm⟩
      · rw [List.mem_singleton.mp hBn] at hp; cases hp
  }
  have habs' : ∀ B ∈ Ω_r.abs, ∀ w ∈ B.vals, absValNoNestedRef w = Bool.true := fun B hB w hw => by
    rcases List.mem_append.mp hB with hB₀ | hBn
    · exact hwf.absNoNestedRef B hB₀ w hw
    · rw [List.mem_singleton.mp hBn] at hw; cases hw
  have hwf' : NestedReorgBaseWF Ω_r ρ' :=
    nestedReorgBaseWF_of_stateRel hwf hrel_step hsym' hproj' hwaits' hpend' habs'
  have hfind : ∀ ℓ', Ω_r.findSharedLoanVal? ℓ' = Ω_l.findSharedLoanVal? ℓ' :=
    introEmptyAbs_findSharedLoanVal? hfresh hwf.uniqueLoanShr
  iintro Hfr
  icases OwnStateNestedBaseFrameAt.destr $$ Hfr with
    ⟨%L, %S, %S_sym, %uMap, %fracsEnv, %loanFracsEnv, %fracsReq, %fracsOut,
      %f_pool, %ls_pool, %edges, %hExt, ⟨%hp, %hedges⟩, Henv, Habs, Hpool, Hsb⟩
  rcases hp with ⟨hnd, hsb_nd, hsb_dom, hproj_dom, hls, hcov, hpool_res, hshr_e, hshr_a,
    hqt, hS, hval, hagree, hL_ext, hS_ext, hdag⟩
  let fracsReq' : AbsId → FracMap := fun a => if a == absId then FracMap.empty else fracsReq a
  let fracsOut' : AbsId → FracMap := fun a => if a == absId then FracMap.empty else fracsOut a
  have hne_old : ∀ B ∈ Ω_l.abs, B.absId ≠ absId ∧ absId ∉ B.waitsOn := fun B hB =>
    ⟨fun he => hfresh ⟨B, hB, he⟩, fun hw => by
      obtain ⟨T, hT, hTid⟩ := hwf.waitsOnWF.targets_exist B hB absId hw
      exact hfresh ⟨T, hT, hTid⟩⟩
  ihave Habs_old : OwnAbsListNested (GF := GF) γt M L S S_sym ρ' ctx' fracsReq' fracsOut' Ω_l.abs
      (edgesExtraOuts edges) (edgesExtraIns edges)
      (edgesExtraShrOuts edges) (edgesExtraShrIns edges) $$ [Habs]
  · iapply (OwnAbsListNested.congr_fracs (fracsReq := fracsReq) (fracsOut := fracsOut)
      (fun B hB => by simp [fracsReq', (hne_old B hB).1])
      (fun B hB => by simp [fracsOut', (hne_old B hB).1]))
    iapply (OwnAbsListNested.congr_ctx_fresh hne_old)
    iapply (OwnAbsListNested.congr_env fun B hB => by
      have hne := (hne_old B hB).1
      cases B.isStatic <;> simp [ρ', SemEnv.getBack, SemEnv.setBack, hne]) $$ Habs
  have hexO := edgesExtraOuts_fresh_absId hedges hfresh
  have hexI := edgesExtraIns_fresh_absId hedges hfresh
  have hexSO := edgesExtraShrOuts_fresh_absId hedges hfresh
  have hexSI := edgesExtraShrIns_fresh_absId hedges hfresh
  ihave HA_new : OwnAbsEntryNested (GF := GF) γt M L S S_sym ρ' ctx'
      (fracsReq' A_new.absId) (fracsOut' A_new.absId) A_new
      (edgesExtraOuts edges A_new.absId) (edgesExtraIns edges A_new.absId)
      (edgesExtraShrOuts edges A_new.absId) (edgesExtraShrIns edges A_new.absId) $$ []
  · dsimp only [A_new]
    rw [hexO, hexI, hexSO, hexSI]
    simp only [fracsReq', fracsOut', beq_self_eq_true, ↓reduceIte]
    iapply (empty_ownAbsEntryNested (by simp [ρ']) (by simp [ctx']))
  ihave Habs' : OwnAbsListNested (GF := GF) γt M L S S_sym ρ' ctx' fracsReq' fracsOut' Ω_r.abs
      (edgesExtraOuts edges) (edgesExtraIns edges)
      (edgesExtraShrOuts edges) (edgesExtraShrIns edges) $$ [Habs_old HA_new]
  · dsimp only [Ω_r, State.pushAbs]
    iapply (OwnAbsListNested.pushAbs Ω_l.abs A_new
      (edgesExtraOuts edges) (edgesExtraIns edges)
      (edgesExtraShrOuts edges) (edgesExtraShrIns edges)).2
    iframe Habs_old HA_new
  have hfold_out : foldAbsFrac Ω_r.abs fracsOut' = foldAbsFrac Ω_l.abs fracsOut := by
    dsimp only [Ω_r, State.pushAbs]
    rw [foldAbsFrac_append, foldAbsFrac_congr (f₂ := fracsOut) (fun B hB => by
      simp [fracsOut', (hne_old B hB).1])]
    simp [A_new, foldAbsFrac, fracsOut', FracMap.add_empty]
  have hsb_eq : stateValSymBs Ω_r = stateValSymBs Ω_l := by
    simp [stateValSymBs, Ω_r, State.pushAbs, A_new]
  have hcls_iff : ∀ ℓ', Ω_r.containsLoanShr ℓ' ↔ Ω_l.containsLoanShr ℓ' := fun ℓ' => by
    refine ⟨fun h => h.imp id fun ⟨B, hB, hc⟩ => ?_,
            fun h => h.imp id fun ⟨B, hB, hc⟩ => ⟨B, List.mem_append_left _ hB, hc⟩⟩
    rcases List.mem_append.mp hB with hB₀ | hBn
    · exact ⟨B, hB₀, hc⟩
    · rw [List.mem_singleton.mp hBn] at hc; cases hc
  have hcbr_iff : ∀ ℓ', Ω_r.containsBorrowShrRes ℓ' ↔ Ω_l.containsBorrowShrRes ℓ' := fun ℓ' => by
    refine ⟨fun h => h.imp id fun ⟨B, hB, hc⟩ => ?_,
            fun h => h.imp id fun ⟨B, hB, hc⟩ => ⟨B, List.mem_append_left _ hB, hc⟩⟩
    rcases List.mem_append.mp hB with hB₀ | hBn
    · exact ⟨B, hB₀, hc⟩
    · rw [List.mem_singleton.mp hBn] at hc; cases hc
  have hclm_iff : ∀ ℓ', Ω_r.containsLoanMut ℓ' ↔ Ω_l.containsLoanMut ℓ' := fun ℓ' => by
    refine ⟨fun h => h.imp id fun ⟨B, hB, hc⟩ => ?_,
            fun h => h.imp id fun ⟨B, hB, hc⟩ => ⟨B, List.mem_append_left _ hB, hc⟩⟩
    rcases List.mem_append.mp hB with hB₀ | hBn
    · exact ⟨B, hB₀, hc⟩
    · rw [List.mem_singleton.mp hBn] at hc; cases hc
  have hedges' : HandoffEdgesWF Ω_r edges := fun e he => by
    obtain ⟨⟨P, hP, h1⟩, ⟨C, hC, h2, h3⟩⟩ := hedges e he
    exact ⟨⟨P, List.mem_append_left _ hP, h1⟩, ⟨C, List.mem_append_left _ hC, h2, h3⟩⟩
  have hExt' : ExtSymCtxPin S_sym_ext S_sym Ω_r := fun σ sr hs => by
    obtain ⟨⟨B, hB, τ₀, R₀, hp₀⟩, hnopl, hnv, hSs⟩ := hExt σ sr hs
    refine ⟨⟨B, List.mem_append_left _ hB, τ₀, R₀, hp₀⟩,
      fun C hC p hpc hpl => ?_, fun hc => ?_, hSs⟩
    · rcases List.mem_append.mp hC with hC₀ | hCn
      · exact hnopl C hC₀ p hpc hpl
      · rw [List.mem_singleton.mp hCn] at hpc; cases hpc
    · rcases hc with hE | ⟨C, hC, hcs⟩
      · exact hnv (.inl hE)
      · rcases List.mem_append.mp hC with hC₀ | hCn
        · exact hnv (.inr ⟨C, hC₀, hcs⟩)
        · rw [List.mem_singleton.mp hCn] at hcs; cases hcs
  isplitl []; · ipureintro; exact hwf'
  unfold OwnStateNestedBaseFrameAt OwnStateNested
  iexists L, S, S_sym, uMap, fracsEnv, loanFracsEnv, fracsReq', fracsOut', f_pool, ls_pool
  isplitl []; · ipureintro; exact hExt'
  iexists edges
  isplitl []
  · ipureintro
    have henv_eq : (Ω_l.pushAbs A_new).env = Ω_l.env := rfl
    have hfold_out' : foldAbsFrac (Ω_l.pushAbs A_new).abs fracsOut' = foldAbsFrac Ω_l.abs fracsOut := hfold_out
    rw [hsb_eq]
    refine ⟨⟨hwf'.wf.allUniqueAbs, hsb_nd, hsb_dom,
      (fun B hB p hp hnp => by
        rcases List.mem_append.mp hB with hB₀ | hBn
        · exact hproj_dom B hB₀ p hp hnp
        · rw [List.mem_singleton.mp hBn] at hp; cases hp),
      hls, hcov,
      fun ℓ' hc' => hpool_res ℓ' ((hcls_iff ℓ').mp hc'),
      (fun ℓ' hex => by rw [henv_eq, hfold_out']; exact hshr_e ℓ' hex),
      (fun ℓ' B hB hcs => by
        rw [henv_eq, hfold_out']
        rcases List.mem_append.mp hB with hB₀ | hBn
        · rw [show fracsReq' B.absId = fracsReq B.absId by simp [fracsReq', (hne_old B hB₀).1]]
          exact hshr_a ℓ' B hB₀ hcs
        · rw [List.mem_singleton.mp hBn] at hcs; cases hcs),
      (fun ℓ' q' hq => by
        obtain ⟨hb, hn, hft⟩ := hqt ℓ' q' hq
        exact ⟨(hcbr_iff ℓ').mpr hb, fun hc => hn ((hcls_iff ℓ').mp hc), by rw [henv_eq, hfold_out']; exact hft⟩),
      (fun ℓ' hs => by rw [henv_eq, hfold_out'] at hs; exact hS ℓ' hs),
      fun ℓ' v_shr hf' => hval ℓ' v_shr ((hfind ℓ').symm.trans hf'),
      (hagree.congr_env (fun _ _ => rfl)).congr_state (fun ℓ' _ _ => hfind ℓ') (fun ℓ' _ => hfind ℓ'),
      (fun ℓ' ℓ_pl hLe => by
        obtain ⟨hcl, hncs, hncm, hLeq⟩ := hL_ext ℓ' ℓ_pl hLe
        exact ⟨hcl.imp id fun ⟨B, hB, hc⟩ => ⟨B, List.mem_append_left _ hB, hc⟩,
          fun hc => hncs ((hcls_iff ℓ').mp hc),
          fun hc => hncm ((hclm_iff ℓ').mp hc), hLeq⟩),
      hS_ext,
      (fun P hP => by
        rcases List.mem_append.mp hP with hP₀ | hPn
        · have hneP := (hne_old P hP₀).1
          obtain ⟨hnd_c, hiff, hed, hcons⟩ := hdag P hP₀
          refine ⟨by simpa [ctx', hneP] using hnd_c,
            fun cid => ?_,
            fun cid => by simpa [ctx', hneP] using hed cid,
            by simpa [ctx', hneP] using hcons⟩
          simp only [beq_false_of_ne hneP, Bool.false_eq_true, ↓reduceIte, hiff]
          constructor
          · rintro ⟨C, hC, hCid, hCw⟩
            exact ⟨C, List.mem_append_left _ hC, hCid, hCw⟩
          · rintro ⟨C, hC, hCid, hCw⟩
            rcases List.mem_append.mp hC with hC₀ | hCn
            · exact ⟨C, hC₀, hCid, hCw⟩
            · rw [List.mem_singleton.mp hCn] at hCw; cases hCw
        · rw [List.mem_singleton.mp hPn]
          refine ⟨by simp [A_new], fun cid => ?_, fun cid => by simp [A_new, RegionAbs.edgeOutTysFor],
            by simp [A_new, RegionAbs.consumers]⟩
          simp only [A_new, beq_self_eq_true, ↓reduceIte, List.not_mem_nil, false_iff]
          rintro ⟨C, hC, _, hCw⟩
          rcases List.mem_append.mp hC with hC₀ | hCn
          · exact (hne_old C hC₀).2 hCw
          · rw [List.mem_singleton.mp hCn] at hCw; cases hCw)⟩, hedges'⟩
  rw [hsb_eq]
  have hvars_eq : ρ'.vars = ρ.vars := rfl
  rw [hvars_eq]
  dsimp only [Ω_r, State.pushAbs]
  iframe Henv Habs' Hpool Hsb

end StaticStateRelSound

end LeanDev.LLBCSharp.IrisWP
