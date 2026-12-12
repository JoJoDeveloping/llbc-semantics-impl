import LeanDev.LLBCSharp.IrisWP.ReorgSoundNestedLift
import LeanDev.LLBCSharp.IrisWP.StaticRegionsWFExt

/-!
# Stage 1b `'static` Reorganization Soundness (`ReorgSoundStatic`)

Proves `NestedReorgBaseWF` preservation and `OwnStateNestedBaseFrameAt` simulation soundness
for all four `'static` reorganization rules of `ReorgITreeM`:
1. `reorg_dropStaticMut_nested_sound` (`ReorgITreeM.dropStaticMut`)
2. `reorg_dropStaticLoanMut_nested_sound` (`ReorgITreeM.dropStaticLoanMut`)
3. `reorg_freezeStatic_nested_sound` (`ReorgITreeM.freezeStatic`)
4. `reorg_clearStaticAbs_nested_sound` (`ReorgITreeM.clearStaticAbs`)
-/

namespace LeanDev.LLBCSharp.IrisWP

open _root_.Iris _root_.Iris.Std _root_.Iris.Algebra _root_.Iris.BI
open _root_.Iris.ProofMode
open LeanDev.LLBC.Iris
open LeanDev.LLBCSharp

section ReorgStaticHelpers

variable {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
  {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]

private theorem sublist_drop_mid {α : Type} (xs ys zs : List α) :
    (xs ++ zs).Sublist (xs ++ ys ++ zs) := by
  rw [List.append_assoc]
  exact (List.Sublist.refl xs).append (List.sublist_append_right ys zs)

private theorem sublist_flatMap_filter {α β : Type} (p : α → Bool) (f : α → List β) :
    ∀ xs : List α, ((xs.filter p).flatMap f).Sublist (xs.flatMap f)
  | [] => .slnil
  | x :: xs => by
    rw [List.filter_cons]
    cases p x with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, List.flatMap_cons]
      exact (sublist_flatMap_filter p f xs).trans (List.sublist_append_right _ _)
    | true =>
      simp only [↓reduceIte, List.flatMap_cons]
      exact (List.Sublist.refl (f x)).append (sublist_flatMap_filter p f xs)

private theorem pure_forall_entails {α : Type} {P : IProp GF} {φ : α → Prop}
    (h : ∀ a, P ⊢ ⌜φ a⌝) : P ⊢ ⌜∀ a, φ a⌝ :=
  (BI.forall_intro h).trans BI.pure_forall.2

private theorem valAllSymBs_eq_nil_of_isPlainVal {v : Val}
    (hp : v.isPlainVal = Bool.true) : valAllSymBs v = [] := by
  induction v <;> simp_all [LLBCSharp.Val.isPlainVal, valAllSymBs]

private theorem valContainsSymBWithTy_false_of_isPlainVal {v : Val}
    (hp : v.isPlainVal = Bool.true) (σ : SymId) (τ : Ty) :
    valContainsSymBWithTy v σ τ = Bool.false := by
  induction v <;> simp_all [LLBCSharp.Val.isPlainVal, valContainsSymBWithTy]

private theorem activeLoansMutData_eq_nil_of_isPlainVal {v : Val}
    (hp : v.isPlainVal = Bool.true) : v.activeLoansMutData = [] := by
  induction v <;> simp_all [LLBCSharp.Val.isPlainVal, LLBCSharp.Val.activeLoansMutData]

private theorem activeBorrowsMutData_eq_nil_of_isPlainVal {v : Val}
    (hp : v.isPlainVal = Bool.true) : v.activeBorrowsMutData = [] := by
  induction v <;> simp_all [LLBCSharp.Val.isPlainVal, LLBCSharp.Val.activeBorrowsMutData]

private theorem valShrNodes_false_of_isPlainVal {v : Val}
    (hp : v.isPlainVal = Bool.true) (ℓ : Loan) :
    ∀ p : LLBC.ValHole, ¬ valShrNodes v ℓ p := by
  induction v with
  | lit _ | rawPtr _ _ _ | sym _ _ => intro _ h; exact h
  | bot _ | loanMut _ _ | borrowMut _ _ | borrowShr _ _ | borrowRes _ _
  | loanShr _ _ | symB _ _ | ignored _ => simp [LLBCSharp.Val.isPlainVal] at hp
  | left _ _ ih | right _ _ ih =>
    rintro _ ⟨q, _, hq⟩; exact ih hp q hq
  | pair _ _ ih₀ ih₁ =>
    simp only [LLBCSharp.Val.isPlainVal, Bool.and_eq_true] at hp
    rintro _ (⟨q, _, hq⟩ | ⟨q, _, hq⟩)
    · exact ih₀ hp.1 q hq
    · exact ih₁ hp.2 q hq

private theorem valShrTriples_false_of_isPlainVal {v : Val}
    (hp : v.isPlainVal = Bool.true) (ℓ_s : Loan) (p : LLBC.ValHole) (ℓ : Loan) :
    ¬ valShrTriples v ℓ_s p ℓ := by
  induction v with
  | lit _ | rawPtr _ _ _ | sym _ _ => intro h; exact h
  | bot _ | loanMut _ _ | borrowMut _ _ | borrowShr _ _ | borrowRes _ _
  | loanShr _ _ | symB _ _ | ignored _ => simp [LLBCSharp.Val.isPlainVal] at hp
  | left _ _ ih | right _ _ ih => exact ih hp
  | pair _ _ ih₀ ih₁ =>
    simp only [LLBCSharp.Val.isPlainVal, Bool.and_eq_true] at hp
    rintro (h₀ | h₁)
    · exact ih₀ hp.1 h₀
    · exact ih₁ hp.2 h₁

private theorem valShrTriples_loanShr_plain_false {ℓ₀ : Loan} {v : Val}
    (hp : v.isPlainVal = Bool.true) (ℓ_s : Loan) (p : LLBC.ValHole) (ℓ : Loan) :
    ¬ valShrTriples (.loanShr ℓ₀ v) ℓ_s p ℓ := by
  rintro (⟨_, hn⟩ | ht)
  · exact valShrNodes_false_of_isPlainVal hp ℓ p hn
  · exact valShrTriples_false_of_isPlainVal hp ℓ_s p ℓ ht

private theorem valContainsSymWithTy_of_update_bot_static {z z' : Val} {vh : ValHole} {τ_b : Ty}
    {σ : SymId} {τ : Ty} (hvu : z.update vh (.bot τ_b) = some z')
    (hc : valContainsSymWithTy z' σ τ = Bool.true) :
    valContainsSymWithTy z σ τ = Bool.true := by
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
      obtain ⟨a', ha', rfl⟩ := hvu
      simpa [valContainsSymWithTy] using ih ha' (by simpa [valContainsSymWithTy] using hc)

private theorem valContainsSymBWithTy_eq_of_update_noSymB {z z' u w : Val} {vh : ValHole}
    {σ : SymId} {τ : Ty}
    (hvl : z.lookup vh = some u) (hvu : z.update vh w = some z')
    (hu : valContainsSymBWithTy u σ τ = Bool.false)
    (hw : valContainsSymBWithTy w σ τ = Bool.false) :
    valContainsSymBWithTy z' σ τ = valContainsSymBWithTy z σ τ := by
  induction z generalizing vh z' with
  | pair a b iha ihb =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
    · simp only [Val.lookup, Val.update, Option.some.injEq] at hvl hvu; subst hvl hvu; rw [hw, hu]
    · rw [Val.lookup_prepend] at hvl; rw [Val.update_prepend] at hvu
      cases δ <;> simp only [Val.lookup, Option.bind_some, Option.bind_none,
        Option.map_eq_some_iff] at hvl hvu <;> try contradiction
      · obtain ⟨a', ha', rfl⟩ := hvu; simp [valContainsSymBWithTy, iha hvl ha']
      · obtain ⟨b', hb', rfl⟩ := hvu; simp [valContainsSymBWithTy, ihb hvl hb']
  | left a _ ih | right a _ ih | borrowMut _ a ih | loanShr _ a ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
    · simp only [Val.lookup, Val.update, Option.some.injEq] at hvl hvu; subst hvl hvu; rw [hw, hu]
    · rw [Val.lookup_prepend] at hvl; rw [Val.update_prepend] at hvu
      cases δ <;> simp only [Val.lookup, Option.bind_some, Option.bind_none,
        Option.map_eq_some_iff] at hvl hvu <;> try contradiction
      obtain ⟨a', ha', rfl⟩ := hvu; simpa [valContainsSymBWithTy] using ih hvl ha'
  | _ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, _, rfl⟩
    · simp only [Val.lookup, Val.update, Option.some.injEq] at hvl hvu; subst hvl hvu; rw [hw, hu]
    · rw [Val.lookup_prepend] at hvl; cases δ <;> cases hvl

private theorem stateContainsSymBWithTy_iff_of_env_update_noSymB {Ω Ω' : State} {h : Hole} {u w : Val}
    (hlook : Ω.lookup h = some u) (hnotInAbs : h.insideAbs = Bool.false)
    (hupd : Ω.update h w = some Ω')
    (hu : ∀ σ τ, valContainsSymBWithTy u σ τ = Bool.false)
    (hw : ∀ σ τ, valContainsSymBWithTy w σ τ = Bool.false)
    (σ : SymId) (τ : Ty) :
    stateContainsSymBWithTy Ω' σ τ ↔ stateContainsSymBWithTy Ω σ τ := by
  obtain ⟨id₀, v_r, v_r', _, hget, hvl, hvu, rfl⟩ :=
    id_lookup_update_of_insideAbs_false hnotInAbs hlook hupd
  have heq := valContainsSymBWithTy_eq_of_update_noSymB hvl hvu (hu σ τ) (hw σ τ)
  constructor
  · rintro (⟨id', z', hg', hcz⟩ | ⟨B, hB, z, hz, hcz⟩)
    · by_cases hid' : id' = id₀
      · subst hid'; rw [State.set_self] at hg'; cases hg'
        exact .inl ⟨id', v_r, hget, heq ▸ hcz⟩
      · rw [State.set_ne _ _ hid'] at hg'; exact .inl ⟨id', z', hg', hcz⟩
    · exact .inr ⟨B, hB, z, hz, hcz⟩
  · rintro (⟨id', z, hg, hcz⟩ | ⟨B, hB, z, hz, hcz⟩)
    · by_cases hid' : id' = id₀
      · subst hid'; rw [hget] at hg; cases hg
        exact .inl ⟨id', v_r', State.set_self .., heq.symm ▸ hcz⟩
      · exact .inl ⟨id', z, by rwa [State.set_ne _ _ hid'], hcz⟩
    · exact .inr ⟨B, hB, z, hz, hcz⟩

private theorem containsLoan_of_val_lookup_update_false_static {z z' u w : Val} {vh : ValHole} {ℓ : Loan}
    (hvl : z.lookup vh = some u) (hvu : z.update vh w = some z')
    (hno : u.containsLoan ℓ = Bool.false) (hc : z.containsLoan ℓ = Bool.true) :
    z'.containsLoan ℓ = Bool.true := by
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
      · obtain ⟨a', ha', rfl⟩ := hvu; simp only [Val.containsLoan, Bool.or_eq_true] at hc ⊢
        exact hc.imp (iha hvl ha') id
      · obtain ⟨b', hb', rfl⟩ := hvu; simp only [Val.containsLoan, Bool.or_eq_true] at hc ⊢
        exact hc.imp id (ihb hvl hb')
  | left a _ ih | right a _ ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
    · simp only [Val.lookup, Option.some.injEq] at hvl; subst hvl; rw [hc] at hno; cases hno
    · rw [Val.lookup_prepend] at hvl; rw [Val.update_prepend] at hvu
      cases δ <;> simp only [Val.lookup, Option.bind_some, Option.bind_none,
        Option.map_eq_some_iff] at hvl hvu <;> try contradiction
      obtain ⟨a', ha', rfl⟩ := hvu
      simpa [Val.containsLoan] using ih hvl ha' (by simpa [Val.containsLoan] using hc)
  | borrowMut ℓ₀ a ih | loanShr ℓ₀ a ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
    · simp only [Val.lookup, Option.some.injEq] at hvl; subst hvl; rw [hc] at hno; cases hno
    · rw [Val.lookup_prepend] at hvl; rw [Val.update_prepend] at hvu
      cases δ <;> simp only [Val.lookup, Option.bind_some, Option.bind_none,
        Option.map_eq_some_iff] at hvl hvu <;> try contradiction
      obtain ⟨a', ha', rfl⟩ := hvu
      simp only [Val.containsLoan, Bool.or_eq_true] at hc ⊢
      exact hc.imp id (ih hvl ha')

private theorem containsBorrowShrRes_of_val_lookup_update_false_static {z z' u w : Val} {vh : ValHole} {ℓ : Loan}
    (hvl : z.lookup vh = some u) (hvu : z.update vh w = some z')
    (hno : u.containsBorrowShrRes ℓ = Bool.false) (hc : z.containsBorrowShrRes ℓ = Bool.true) :
    z'.containsBorrowShrRes ℓ = Bool.true := by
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
      · obtain ⟨a', ha', rfl⟩ := hvu; simp only [Val.containsBorrowShrRes, Bool.or_eq_true] at hc ⊢
        exact hc.imp (iha hvl ha') id
      · obtain ⟨b', hb', rfl⟩ := hvu; simp only [Val.containsBorrowShrRes, Bool.or_eq_true] at hc ⊢
        exact hc.imp id (ihb hvl hb')
  | left a _ ih | right a _ ih | borrowMut _ a ih | loanShr _ a ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
    · simp only [Val.lookup, Option.some.injEq] at hvl; subst hvl; rw [hc] at hno; cases hno
    · rw [Val.lookup_prepend] at hvl; rw [Val.update_prepend] at hvu
      cases δ <;> simp only [Val.lookup, Option.bind_some, Option.bind_none,
        Option.map_eq_some_iff] at hvl hvu <;> try contradiction
      obtain ⟨a', ha', rfl⟩ := hvu
      simpa [Val.containsBorrowShrRes] using ih hvl ha' (by simpa [Val.containsBorrowShrRes] using hc)

private theorem containsLoanMut_of_update_bot_static {z z' : Val} {vh : ValHole} {τ_b : Ty} {ℓ : Loan}
    (hvu : z.update vh (.bot τ_b) = some z')
    (hc : z'.containsLoanMut ℓ = Bool.true) :
    z.containsLoanMut ℓ = Bool.true := by
  induction z generalizing vh z' with
  | pair a b iha ihb =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
    · simp [Val.update] at hvu; subst hvu; cases hc
    · rw [Val.update_prepend] at hvu
      cases δ <;> simp only [Option.map_eq_some_iff] at hvu <;> try contradiction
      · obtain ⟨a', ha', rfl⟩ := hvu; simp only [Val.containsLoanMut, Bool.or_eq_true] at hc ⊢
        exact hc.imp (iha ha') id
      · obtain ⟨b', hb', rfl⟩ := hvu; simp only [Val.containsLoanMut, Bool.or_eq_true] at hc ⊢
        exact hc.imp id (ihb hb')
  | left a _ ih | right a _ ih | borrowMut _ a ih | loanShr _ a ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
    · simp [Val.update] at hvu; subst hvu; cases hc
    · rw [Val.update_prepend] at hvu
      cases δ <;> simp only [Option.map_eq_some_iff] at hvu <;> try contradiction
      obtain ⟨a', ha', rfl⟩ := hvu
      simpa [Val.containsLoanMut] using ih ha' (by simpa [Val.containsLoanMut] using hc)
  | _ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, _, rfl⟩
    · simp [Val.update] at hvu; subst hvu; cases hc
    · rw [Val.update_prepend] at hvu; cases δ <;> cases hvu

private theorem ExtSymCtxPin.of_update_static {S_sym_ext S_sym : SymCtx} {Ω Ω' : State}
    {h : Hole} {τ_b : Ty} (hpin : ExtSymCtxPin S_sym_ext S_sym Ω)
    (hnotInAbs : h.insideAbs = Bool.false)
    (hupd : Ω.update h (.bot τ_b) = some Ω') :
    ExtSymCtxPin S_sym_ext S_sym Ω' := by
  have habs := State.update_abs_eq_of_not_insideAbs hnotInAbs hupd
  intro σ sr hs
  obtain ⟨⟨A, hA, τ, R, hp⟩, hnl, hnv, hss⟩ := hpin σ sr hs
  refine ⟨⟨A, habs ▸ hA, τ, R, hp⟩, fun B hB => hnl B (habs ▸ hB), fun hc => ?_, hss⟩
  rcases EnvStateITree.containsValsSym_of_update hupd hc with hwc | hΩc
  · cases hwc
  · exact hnv hΩc

private theorem ExtSymCtxPin.of_updateAbsVals_sub_sym {S_sym_ext S_sym : SymCtx} {Ω : State}
    {A : RegionAbs} {vals' : List Val}
    (hpin : ExtSymCtxPin S_sym_ext S_sym Ω)
    (hsym_sub : ∀ σ, (∃ v ∈ vals', v.containsSym σ = Bool.true) → Ω.containsValsSym σ) :
    ExtSymCtxPin S_sym_ext S_sym (Ω.updateAbsVals A.absId vals') := by
  intro σ sr hs
  obtain ⟨⟨B, hB, τ, R, hp⟩, hnl, hnv, hss⟩ := hpin σ sr hs
  refine ⟨⟨if B.absId == A.absId then { B with vals := vals' } else B, List.mem_map_of_mem hB,
      τ, R, by split <;> exact hp⟩,
    fun C' hC' p hp' => by
      obtain ⟨C, hC, rfl⟩ := List.mem_map.mp hC'
      exact hnl C hC p (by split at hp' <;> exact hp'),
    fun hc => hnv ?_, hss⟩
  rcases hc with ⟨id, v, hg, hvc⟩ | ⟨C', hC', hcs⟩
  · exact .inl ⟨id, v, hg, hvc⟩
  · obtain ⟨C, hC, rfl⟩ := List.mem_map.mp hC'
    by_cases he : (C.absId == A.absId) = Bool.true
    · simp only [he, ↓reduceIte, RegionAbs.containsValsSym, List.any_eq_true] at hcs
      exact hsym_sub σ hcs
    · simp only [Bool.eq_false_iff.mpr he, Bool.false_eq_true, ↓reduceIte] at hcs
      exact .inr ⟨C, hC, hcs⟩

private theorem PartialStateWF.of_baseWF_bundle {Ω Ω' : State} (hwf : PartialStateWF Ω)
    (h : (Ω.AllUniqueAbs → Ω'.AllUniqueAbs) ∧
      (Ω.NoMixedLoans → Ω'.NoMixedLoans) ∧
      (Ω.UniqueSym → Ω'.UniqueSym) ∧
      (Ω.UniqueLoanMut → Ω'.UniqueLoanMut) ∧
      (Ω.UniqueBorrowMut → Ω'.UniqueBorrowMut) ∧
      (Ω.NoStackedLoanShr → Ω'.NoStackedLoanShr) ∧
      (Ω.EnvIsEnvVal → Ω'.EnvIsEnvVal) ∧
      (Ω.SharedLoansTyped → Ω'.SharedLoansTyped) ∧
      (Ω.LoanShrClean → Ω'.LoanShrClean) ∧
      (Ω.UniqueLoanShr → Ω'.UniqueLoanShr)) :
    PartialStateWF Ω' :=
  ⟨h.1 hwf.allUniqueAbs, h.2.1 hwf.noMixedLoans, h.2.2.1 hwf.uniqueSym,
   h.2.2.2.1 hwf.uniqueLoanMut, h.2.2.2.2.1 hwf.uniqueBorrowMut,
   h.2.2.2.2.2.1 hwf.noStackedLoanShr, h.2.2.2.2.2.2.1 hwf.envIsEnvVal,
   h.2.2.2.2.2.2.2.1 hwf.sharedLoansTyped⟩

/-! ## Section 1: `ReorgITreeM.dropStaticMut` -/

theorem NestedReorgBaseWF.preserves_dropStaticMut {Ω Ω' : State} {ρ : SemEnv Eff}
    {h_bor : Hole} {ℓ : Loan} {v_plain : Val} {A : RegionAbs} {τ : Ty}
    (hwf : NestedReorgBaseWF Ω ρ)
    (hlook : Ω.lookup h_bor = some (.borrowMut ℓ v_plain))
    (hnotInBor : h_bor.insideBorrowedValue = Bool.false)
    (hnotInAbs : h_bor.insideAbs = Bool.false)
    (hplain : v_plain.isPlainVal = Bool.true)
    (hA : A ∈ Ω.abs) (hstatic : A.isStatic = Bool.true)
    (hloan : .loanMut ℓ τ ∈ A.vals)
    (hnoBor : τ.hasBorrows = Bool.false) (hnr : τ.noRawPtrRegions = Bool.true)
    (hupd : Ω.update h_bor (.bot (.refMut 0 v_plain.ty)) = some Ω') :
    NestedReorgBaseWF Ω' ρ := by
  have hreorg : ReorgITreeM (E := Eff) (R := PUnit) .llbcSharp Ω Ω' (fun _ => .panic) (fun _ => .panic) :=
    .dropStaticMut hlook hnotInBor hnotInAbs hplain hA hstatic hloan hnoBor hnr hupd
  have hbase := dropStaticBor_preserves_baseWF hlook hnotInBor hnotInAbs hupd
  have hpwf' := PartialStateWF.of_baseWF_bundle hwf.wf hbase
  have hclean' := hbase.2.2.2.2.2.2.2.2.1 hwf.loanShrClean
  have hu' := hbase.2.2.2.2.2.2.2.2.2 hwf.uniqueLoanShr
  obtain ⟨hebl', hshr'⟩ := hreorg.preserves_borrowsHaveLoan hwf.uniqueLoanShr
    hwf.envBorrowsHaveLoan hwf.sharedLoansBorrowsHaveLoan
  obtain ⟨id₀, v_r, v_r', _, hget, _, hvu, rfl⟩ :=
    id_lookup_update_of_insideAbs_false hnotInAbs hlook hupd
  have hsym' : StateSymWT (Ω.set id₀ v_r') ρ := fun σ τ' hc => by
    apply hwf.symWT σ τ'
    rcases hc with ⟨id', w', hg', hwc⟩ | ⟨B, hB, w, hw, hwc⟩
    · by_cases hid' : id' = id₀
      · subst hid'; rw [State.set_self] at hg'; cases hg'
        exact .inl ⟨id', v_r, hget, valContainsSymWithTy_of_update_bot_static hvu hwc⟩
      · rw [State.set_ne _ _ hid'] at hg'; exact .inl ⟨id', w', hg', hwc⟩
    · exact .inr ⟨B, by simpa [State.set] using hB, w, hw, hwc⟩
  have hproj' : StateProjWF (Ω.set id₀ v_r') :=
    hwf.projWF.of_projs_preserved rfl
      (fun B hB => hwf.projWF.inSlotNodup B hB)
      (fun B hB => hwf.projWF.outSlotNodup B hB)
      (fun σ hm => by
        rcases mem_stateValSymBs_of_update hwf.wf.allUniqueAbs hupd hm with h₀ | hbot
        · exact h₀
        · simp [valAllSymBs] at hbot)
      (stateContainsSymBWithTy_iff_of_env_update_noSymB hlook hnotInAbs hupd
        (fun σ' τ' => by simpa [valContainsSymBWithTy] using valContainsSymBWithTy_false_of_isPlainVal hplain σ' τ')
        (fun _ _ => rfl))
  exact ⟨hpwf', hu', hclean', hebl', hshr', hsym', hproj',
    hreorg.preserves_waitsOnWF hwf.waitsOnWF,
    dropStaticMut_preserves_pendingProjWF hlook hnotInAbs hplain hupd hwf.pendingProjWF,
    hreorg.preserves_pendingProjSlotWF hwf.wf.uniqueLoanMut hwf.pendingProjSlotWF,
    by simpa [State.set] using hwf.absNoNestedRef,
    hreorg.preserves_staticRegionsWFExt hwf.staticRegionsWF⟩

theorem reorg_dropStaticMut_nested_sound {γt : LLBC.ThreadId} {M : CoPset}
    {bMap : Var → Option PL.BlockId} {qTargets : FracMap}
    {L_ext : Loan → Option LLBC.Loan} {S_ext : ShrCtx} {S_sym_ext : SymCtx} {ctx : NestedResCtx GF}
    {Ω Ω' : State} {ρ : SemEnv Eff}
    {h_bor : Hole} {ℓ : Loan} {v_plain : Val} {A : RegionAbs} {τ : Ty}
    (hwf : NestedReorgBaseWF Ω ρ)
    (hlook : Ω.lookup h_bor = some (.borrowMut ℓ v_plain))
    (hnotInBor : h_bor.insideBorrowedValue = Bool.false)
    (hnotInAbs : h_bor.insideAbs = Bool.false)
    (hplain : v_plain.isPlainVal = Bool.true)
    (hA : A ∈ Ω.abs) (hstatic : A.isStatic = Bool.true)
    (hloan : .loanMut ℓ τ ∈ A.vals)
    (hnoBor : τ.hasBorrows = Bool.false) (hnr : τ.noRawPtrRegions = Bool.true)
    (hupd : Ω.update h_bor (.bot (.refMut 0 v_plain.ty)) = some Ω') :
    ⊢ OwnStateNestedBaseFrameAt (GF := GF) γt M bMap qTargets L_ext S_ext ctx Ω ρ S_sym_ext -∗
      LLBC.Iris.LUpd γt M
        iprop(⌜NestedReorgBaseWF Ω' ρ⌝ ∗
          OwnStateNestedBaseFrameAt γt M bMap qTargets L_ext S_ext ctx Ω' ρ S_sym_ext) := by
  have hwf' := hwf.preserves_dropStaticMut hlook hnotInBor hnotInAbs hplain hA hstatic hloan hnoBor hnr hupd
  have hfind : ∀ ℓ', Ω'.findSharedLoanVal? ℓ' = Ω.findSharedLoanVal? ℓ' :=
    dropStaticMut_findSharedLoanVal? hwf.wf.allUniqueAbs hwf.uniqueLoanShr hlook hnotInBor hplain hupd
  obtain ⟨id, v_root, v_root', _, hget, hvl, hvu, rfl⟩ :=
    id_lookup_update_of_insideAbs_false hnotInAbs hlook hupd
  have hns : h_bor.insideSharedValue = Bool.false :=
    insideSharedValue_false_of_insideBorrowedValue_false hnotInBor
  have hns_vh_s : (holeToValHole h_bor).insideSharedValue = Bool.false := by
    rw [holeToValHole_insideSharedValue]; exact hns
  have hns_vh : (toLLBCValHole (holeToValHole h_bor)).insideSharedValue = Bool.false := by
    rw [insideSharedValue_toLLBCValHole]; exact hns_vh_s
  have hA_lm : Ω.containsLoanMut ℓ :=
    .inr ⟨A, hA, List.any_eq_true.mpr ⟨.loanMut ℓ τ, hloan, by simp [Val.containsLoanMut]⟩⟩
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
  have h_nb_u : ∀ ℓ', (Val.borrowMut ℓ v_plain).containsBorrowShrRes ℓ' = Bool.false := fun ℓ' => by
    have h1 := Val.containsLoan_false_of_isPlainVal hplain ℓ'
    cases hc : v_plain.containsBorrowShrRes ℓ' with
    | false => exact hc
    | true => rw [Val.containsBorrowShrRes_imp_containsLoan hc] at h1; cases h1
  have h_nl_u : ∀ ℓ', (Val.borrowMut ℓ v_plain).containsLoanShr ℓ' = Bool.false := fun ℓ' => by
    have h1 := Val.containsLoan_false_of_isPlainVal hplain ℓ'
    cases hc : v_plain.containsLoanShr ℓ' with
    | false => exact hc
    | true => rw [Val.containsLoan_of_containsLoanShr hc] at h1; cases h1
  ihave %hp_u :
      ⌜(∃ v_in_llbc, u_llbc = .borrowMut (L ℓ) v_in_llbc) ∧
        f_u = FracMap.empty ∧ fl_u = FracMap.empty⌝ $$ [Hu]
  · have hfb : OwnValLoanFrac (GF := GF) γt L S ρ.vars f_u fl_u (.borrowMut ℓ v_plain) u_llbc hu S_sym ⊢
        ⌜∀ ℓ', f_u ℓ' = none⌝ :=
      pure_forall_entails fun ℓ' =>
        OwnValLoanFrac.frac_bor_eq_none_of_not_containsBorrowShrRes (by
          rw [valContainsBorrowShrRes_eq]; exact h_nb_u ℓ')
    have hfl : OwnValLoanFrac (GF := GF) γt L S ρ.vars f_u fl_u (.borrowMut ℓ v_plain) u_llbc hu S_sym ⊢
        ⌜∀ ℓ', fl_u ℓ' = none⌝ :=
      pure_forall_entails fun ℓ' =>
        OwnValLoanFrac.frac_loan_eq_none_of_not_containsLoanShr (h_nl_u ℓ')
    icases ((BI.and_intro .rfl (BI.and_intro hfb hfl)).trans BI.persistent_and_sep_mp) $$ Hu with
      ⟨Hu, %hf_n, %hfl_n⟩
    dsimp only [OwnValLoanFrac]
    icases Hu with ⟨%v_in, %heq, _⟩
    ipureintro
    exact ⟨⟨v_in, heq⟩, funext hf_n, funext hfl_n⟩
  rcases hp_u with ⟨⟨v_in_llbc, hu_eq⟩, hf_u_emp, hfl_u_emp⟩
  subst hu_eq
  have hsz_bot : (toLLBCTy (.refMut 0 v_plain.ty)).sizeof = 1 := by rw [sizeof_toLLBCTy]; rfl
  have hupd_pair : v_root.update (holeToValHole h_bor) (.bot (.refMut 0 v_plain.ty)) = some v_root' ∧
      (loc? = none → valHasNoBorrowMutAndLoans v_root' = Bool.true) :=
    ⟨hvu, fun hnone => valHasNoBorrowMutAndLoans_of_update (hno_loc hnone) rfl hvu⟩
  ihave Hbot_f := OwnValLoanFrac.of_bot (GF := GF) (γt := γt) (L := L) (S := S)
    (ρ := ρ.vars) (.refMut 0 v_plain.ty) hu (S_sym := S_sym)
  icases Hclose_id $$ %(.bot (.refMut 0 v_plain.ty)) %(.bot (toLLBCTy (.refMut 0 v_plain.ty)))
      %hu %FracMap.empty %FracMap.empty %v_root' %hupd_pair Hbot_f with
    ⟨%v_llbc', %hv', ⟨%hvl_upd, %hhl_upd⟩, Hre_id⟩
  have hv'_eq : hv' = hv_root :=
    (Option.some.inj ((dataValUpdate?_self hv_root (holeToValHole h_bor) hhl_hv).symm.trans hhl_upd)).symm
  ihave Hpt' : LLBC.Iris.LUpd γt M (optPointsToLoc (GF := GF) γt loc? v_llbc') $$ [Hpt]
  · cases loc? with
    | none => dsimp only [optPointsToLoc]; iapply LLBC.Iris.LUpd_intro; ipureintro; trivial
    | some loc =>
      dsimp only [optPointsToLoc]
      ihave Hdet := LLBC.Iris.reorg_detachMutBorrow hvl_llbc hvl_upd hsz_bot hns_vh $$ Hpt
      imod Hdet with ⟨Hpt_loc, _Hmut⟩
      iapply LLBC.Iris.LUpd_intro; iexact Hpt_loc
  imod Hpt' with Hpt''
  have hρ_root' : v_root'.isBot = Bool.false → ρ.vars.lookup? (identKey id) = some hv' := fun hb => by
    have hvr_nb : v_root.isBot = Bool.false := by
      rcases Hole.ValHole.cases_head (holeToValHole h_bor) with hh | ⟨δ₀, _, hh⟩
      · rw [hh] at hvu; cases hvu; cases hb
      · rw [hh, Val.update_prepend] at hvu
        cases v_root with
        | bot _ => cases δ₀ <;> simp at hvu
        | _ => rfl
    rw [hv'_eq]; exact hρ_root hvr_nb
  ihave Hid' := Hre_id $$ Hpt'' %hρ_root'
  ihave Hid'' : OwnIdEntry (GF := GF) γt L S S_sym ρ.vars uMap bMap fracsEnv loanFracsEnv id v_root' $$ [Hid']
  · iapply (OwnIdEntry.congr_frac (by simp [hf_id, hf_u_emp, FracMap.empty_add])
      (by simp [hfl_id, hfl_u_emp, FracMap.empty_add])) $$ Hid'
  ihave Henv' := (BI.BigSepM.bigSepM_insert_delete (M := LLBCSharp.StateF)
    (m := Ω.env) (i := id) (x := v_root')).2 $$ [Hid'' Hrest]
  · iframe Hid'' Hrest
  have hfold_e : foldEnvFrac (Ω.set id v_root').env fracsEnv = foldEnvFrac Ω.env fracsEnv := by
    have hfeq : (fun id' => if id' == id then fracsEnv id else fracsEnv id') = fracsEnv :=
      funext fun id' => by by_cases he : id' = id <;> simp [he]
    have h1 := foldEnvFrac_set_of_some fracsEnv (fracsEnv id) hget (w := v_root')
    rw [hfeq] at h1; exact h1.trans (foldEnvFrac_delete fracsEnv hget).symm
  have hfold_l : foldEnvFrac (Ω.set id v_root').env loanFracsEnv = foldEnvFrac Ω.env loanFracsEnv := by
    have hfeq : (fun id' => if id' == id then loanFracsEnv id else loanFracsEnv id') = loanFracsEnv :=
      funext fun id' => by by_cases he : id' = id <;> simp [he]
    have h1 := foldEnvFrac_set_of_some loanFracsEnv (loanFracsEnv id) hget (w := v_root')
    rw [hfeq] at h1; exact h1.trans (foldEnvFrac_delete loanFracsEnv hget).symm
  have hcls_back : ∀ ℓ', (Ω.set id v_root').containsLoanShr ℓ' → Ω.containsLoanShr ℓ' := by
    rintro ℓ' (⟨id', u', hg, hcs⟩ | ⟨B, hB, hcs⟩)
    · by_cases hid' : id' = id
      · subst hid'; rw [State.set_self] at hg; cases hg
        rcases containsLoanShr_of_val_update hvu hcs with h0 | hbot
        · exact .inl ⟨id', v_root, hget, h0⟩
        · cases hbot
      · rw [State.set_ne _ _ hid'] at hg; exact .inl ⟨id', u', hg, hcs⟩
    · exact .inr ⟨B, by simpa [State.set] using hB, hcs⟩
  have hsb_v_perm : (valAllSymBs v_root').Perm (valAllSymBs v_root) := by
    have h := valAllSymBs_update_perm hvl hvu
    simpa [valAllSymBs, valAllSymBs_eq_nil_of_isPlainVal hplain] using h
  have hsb_perm : (stateValSymBs (Ω.set id v_root')).Perm (stateValSymBs Ω) := by
    dsimp only [stateValSymBs, State.set]
    exact ((stateEnvSymBs_insert_delete.trans (hsb_v_perm.append_right _)).trans
      (stateEnvSymBs_delete hget).symm).append_right _
  ihave Hsb' : symRawShrBagOf (GF := GF) γt S_sym (stateValSymBs (Ω.set id v_root')) $$ [Hsb]
  · iapply (symRawShrBagOf_perm hsb_perm.symm) $$ Hsb
  iapply LLBC.Iris.LUpd_intro
  isplitl []; · ipureintro; exact hwf'
  unfold OwnStateNestedBaseFrameAt OwnStateNested
  iexists L, S, S_sym, uMap, fracsEnv, loanFracsEnv, fracsReq, fracsOut, f_pool, ls_pool
  isplitl []; · ipureintro; exact ExtSymCtxPin.of_update_static hExt hnotInAbs hupd
  iexists edges
  isplitl []
  · ipureintro
    refine ⟨⟨by simpa [State.set] using hnd,
      hsb_perm.nodup_iff.mpr hsb_nd,
      fun σ hm => hsb_dom σ (hsb_perm.subset hm),
      by simpa [State.set] using hproj_dom,
      hls, hcov,
      fun ℓ' hc' => hpool_res ℓ' (hcls_back ℓ' hc'),
      fun ℓ' ⟨id', u', hg, hcs⟩ => by
        dsimp only [State.set_abs]; rw [hfold_e, hfold_l]
        by_cases hid' : id' = id
        · subst hid'; rw [State.set_self] at hg; cases hg
          rcases containsLoanShr_of_val_update hvu hcs with h0 | hbot
          · exact hshr_e ℓ' ⟨id', v_root, hget, h0⟩
          · cases hbot
        · rw [State.set_ne _ _ hid'] at hg; exact hshr_e ℓ' ⟨id', u', hg, hcs⟩,
      fun ℓ' B hB hcs => by
        dsimp only [State.set_abs]; rw [hfold_e]; exact hshr_a ℓ' B hB hcs,
      fun ℓ' q' hq => by
        obtain ⟨hbor_q, hno_q, hft_q⟩ := hqt ℓ' q' hq
        refine ⟨?_, fun hc' => hno_q (hcls_back ℓ' hc'), ?_⟩
        · rcases hbor_q with ⟨id', u', hg, hc⟩ | ⟨B, hB, hc⟩
          · by_cases hid' : id' = id
            · subst hid'; rw [hget] at hg; cases hg
              exact .inl ⟨id', v_root', State.set_self ..,
                containsBorrowShrRes_of_val_lookup_update_false_static hvl hvu (h_nb_u ℓ') hc⟩
            · exact .inl ⟨id', u', by rwa [State.set_ne _ _ hid'], hc⟩
          · exact .inr ⟨B, hB, hc⟩
        · dsimp only [State.set_abs]; rw [hfold_e]; exact hft_q,
      fun ℓ' hs => by dsimp only [State.set_abs] at hs; rw [hfold_e] at hs; exact hS ℓ' hs,
      fun ℓ' v_shr hf' => by rw [hfind ℓ'] at hf'; exact hval ℓ' v_shr hf',
      hagree.congr_state (fun ℓ' _ _ => hfind ℓ') (fun ℓ' _ => hfind ℓ'),
      fun ℓ' ℓ_pl hLe => by
        obtain ⟨hcl, hnls, hnlm, hLℓ⟩ := hL_ext ℓ' ℓ_pl hLe
        have hne_ℓ : ℓ' ≠ ℓ := fun he => hnlm (he ▸ hA_lm)
        have hno_cl_u : (Val.borrowMut ℓ v_plain).containsLoan ℓ' = Bool.false := by
          simp [Val.containsLoan, beq_false_of_ne hne_ℓ, Val.containsLoan_false_of_isPlainVal hplain ℓ']
        refine ⟨?_, fun hc' => hnls (hcls_back ℓ' hc'), fun hcm' => hnlm ?_, hLℓ⟩
        · rcases hcl with ⟨id', u', hg, hc⟩ | ⟨B, hB, hc⟩
          · by_cases hid' : id' = id
            · subst hid'; rw [hget] at hg; cases hg
              exact .inl ⟨id', v_root', State.set_self ..,
                containsLoan_of_val_lookup_update_false_static hvl hvu hno_cl_u hc⟩
            · exact .inl ⟨id', u', by rwa [State.set_ne _ _ hid'], hc⟩
          · exact .inr ⟨B, hB, hc⟩
        · rcases hcm' with ⟨id', u', hg, hcm⟩ | ⟨B, hB, hcm⟩
          · by_cases hid' : id' = id
            · subst hid'; rw [State.set_self] at hg; cases hg
              exact .inl ⟨id', v_root, hget, containsLoanMut_of_update_bot_static hvu hcm⟩
            · rw [State.set_ne _ _ hid'] at hg; exact .inl ⟨id', u', hg, hcm⟩
          · exact .inr ⟨B, hB, hcm⟩,
      hS_ext, by simpa [State.set] using hdag⟩, by simpa [HandoffEdgesWF, State.set] using hedges⟩
  dsimp only [State.set]; iframe Henv' Habs Hpool Hsb'

/-! ## Section 2: `ReorgITreeM.dropStaticLoanMut` -/

theorem NestedReorgBaseWF.preserves_dropStaticLoanMut {Ω : State} {ρ : SemEnv Eff}
    {A : RegionAbs} {ℓ : Loan} {τ : Ty} {pre suf : List Val}
    (hwf : NestedReorgBaseWF Ω ρ)
    (hA : Ω.findAbs? A.absId = some A)
    (hstatic : A.isStatic = Bool.true)
    (hvals : A.vals = pre ++ [.loanMut ℓ τ] ++ suf)
    (hnoBor : ¬ Ω.containsBorrowMut ℓ)
    (hfreshLoan : (Ω.updateAbsVals A.absId (pre ++ suf)).FreshLoan ℓ)
    (huniq : Ω.UniqueAbsAt A.absId) :
    NestedReorgBaseWF (Ω.updateAbsVals A.absId (pre ++ suf)) ρ := by
  let Ω' := Ω.updateAbsVals A.absId (pre ++ suf)
  have hreorg : ReorgITreeM (E := Eff) (R := PUnit) .llbcSharp Ω Ω' (fun _ => .panic) (fun _ => .panic) :=
    .dropStaticLoanMut hA hstatic hvals hnoBor hfreshLoan huniq
  have hbase := dropStaticLoanMut_preserves_baseWF hA hvals huniq
  have hpwf' := PartialStateWF.of_baseWF_bundle hwf.wf hbase
  have hclean' := hbase.2.2.2.2.2.2.2.2.1 hwf.loanShrClean
  have hu' := hbase.2.2.2.2.2.2.2.2.2 hwf.uniqueLoanShr
  obtain ⟨hebl', hshr'⟩ := hreorg.preserves_borrowsHaveLoan hwf.uniqueLoanShr
    hwf.envBorrowsHaveLoan hwf.sharedLoansBorrowsHaveLoan
  have hsub : ∀ v ∈ pre ++ suf, v ∈ A.vals := fun v hv => by
    rw [hvals]; rcases List.mem_append.mp hv with hp | hs
    · exact List.mem_append_left _ (List.mem_append_left _ hp)
    · exact List.mem_append_right _ hs
  have hsym' : StateSymWT Ω' ρ := fun σ τ' hc => by
    apply hwf.symWT σ τ'
    rcases hc with ⟨id, v, hg, hv⟩ | ⟨B', hB', v, hv, hcv⟩
    · exact .inl ⟨id, v, hg, hv⟩
    · obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hB'
      by_cases he : (B.absId == A.absId) = Bool.true
      · have hBA := State.eq_of_findAbs?_of_uniqueAbsAt hA huniq hB he; subst hBA
        simp only [he, ↓reduceIte] at hv
        exact .inr ⟨B, hB, v, hsub v hv, hcv⟩
      · simp only [Bool.eq_false_iff.mpr he, Bool.false_eq_true, ↓reduceIte] at hv
        exact .inr ⟨B, hB, v, hv, hcv⟩
  have hprojs_map : Ω'.abs.map (fun B => (B.absId, B.projs)) = Ω.abs.map (fun B => (B.absId, B.projs)) := by
    dsimp only [Ω', State.updateAbsVals]; rw [List.map_map]
    exact List.map_congr_left fun B _ => by dsimp only [Function.comp]; split <;> rfl
  have hproj' : StateProjWF Ω' := by
    refine hwf.projWF.of_projs_preserved hprojs_map ?_ ?_ ?_ ?_
    · intro B' hB'
      obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hB'
      by_cases he : (B.absId == A.absId) = Bool.true
      · have hBA := State.eq_of_findAbs?_of_uniqueAbsAt hA huniq hB he; subst hBA
        simp only [he, ↓reduceIte]
        have hinB := hwf.projWF.inSlotNodup B hB
        have hsub_in : ({ B with vals := pre ++ suf } : RegionAbs).inSlotData.Sublist B.inSlotData := by
          dsimp only [RegionAbs.inSlotData, RegionAbs.loansMutData, RegionAbs.projLoansData]
          rw [hvals]
          simp only [List.flatMap_append, List.map_append]
          exact (sublist_drop_mid _ _ _).append_right _
        exact hsub_in.nodup hinB
      · simp only [Bool.eq_false_iff.mpr he, Bool.false_eq_true, ↓reduceIte]
        exact hwf.projWF.inSlotNodup B hB
    · intro B' hB'
      obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hB'
      by_cases he : (B.absId == A.absId) = Bool.true
      · have hBA := State.eq_of_findAbs?_of_uniqueAbsAt hA huniq hB he; subst hBA
        simp only [he, ↓reduceIte]
        have hout_eq : ({ B with vals := pre ++ suf } : RegionAbs).outSlotData = B.outSlotData := by
          simp [RegionAbs.outSlotData, RegionAbs.borrowsMutData, RegionAbs.projBorrowsData,
            hvals, List.flatMap_append, Val.activeBorrowsMutData]
        rw [hout_eq]; exact hwf.projWF.outSlotNodup B hB
      · simp only [Bool.eq_false_iff.mpr he, Bool.false_eq_true, ↓reduceIte]
        exact hwf.projWF.outSlotNodup B hB
    · intro σ hm
      dsimp only [stateValSymBs, Ω', State.updateAbsVals] at hm
      rcases List.mem_append.mp hm with he | ha
      · exact List.mem_append_left _ he
      · obtain ⟨B', hB', hB'm⟩ := List.mem_flatMap.mp ha
        obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hB'
        obtain ⟨v, hv, hvm⟩ := List.mem_flatMap.mp hB'm
        refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨B, hB, List.mem_flatMap.mpr ?_⟩)
        by_cases he : (B.absId == A.absId) = Bool.true
        · have hBA := State.eq_of_findAbs?_of_uniqueAbsAt hA huniq hB he; subst hBA
          simp only [he, ↓reduceIte] at hv; exact ⟨v, hsub v hv, hvm⟩
        · simp only [Bool.eq_false_iff.mpr he, Bool.false_eq_true, ↓reduceIte] at hv; exact ⟨v, hv, hvm⟩
    · intro σ τ'; constructor
      · rintro (hE | ⟨B', hB', v, hv, hcv⟩)
        · exact .inl hE
        · obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hB'
          by_cases he : (B.absId == A.absId) = Bool.true
          · have hBA := State.eq_of_findAbs?_of_uniqueAbsAt hA huniq hB he; subst hBA
            simp only [he, ↓reduceIte] at hv; exact .inr ⟨B, hB, v, hsub v hv, hcv⟩
          · simp only [Bool.eq_false_iff.mpr he, Bool.false_eq_true, ↓reduceIte] at hv
            exact .inr ⟨B, hB, v, hv, hcv⟩
      · rintro (hE | ⟨B, hB, v, hv, hcv⟩)
        · exact .inl hE
        · refine .inr ⟨_, List.mem_map_of_mem hB, v, ?_, hcv⟩
          by_cases he : (B.absId == A.absId) = Bool.true
          · have hBA := State.eq_of_findAbs?_of_uniqueAbsAt hA huniq hB he; subst hBA
            simp only [he, ↓reduceIte]
            rw [hvals] at hv; rcases List.mem_append.mp hv with hpre | hs
            · rcases List.mem_append.mp hpre with hp | hmid
              · exact List.mem_append_left _ hp
              · rw [List.mem_singleton.mp hmid] at hcv; cases hcv
            · exact List.mem_append_right _ hs
          · simp only [Bool.eq_false_iff.mpr he, Bool.false_eq_true, ↓reduceIte]; exact hv
  have hanr' : ∀ B' ∈ Ω'.abs, ∀ w ∈ B'.vals, absValNoNestedRef w = Bool.true := by
    intro B' hB' w hw
    obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hB'
    by_cases he : (B.absId == A.absId) = Bool.true
    · have hBA := State.eq_of_findAbs?_of_uniqueAbsAt hA huniq hB he; subst hBA
      simp only [he, ↓reduceIte] at hw; exact hwf.absNoNestedRef B hB w (hsub w hw)
    · simp only [Bool.eq_false_iff.mpr he, Bool.false_eq_true, ↓reduceIte] at hw
      exact hwf.absNoNestedRef B hB w hw
  exact ⟨hpwf', hu', hclean', hebl', hshr', hsym', hproj',
    hreorg.preserves_waitsOnWF hwf.waitsOnWF,
    dropStaticLoanMut_preserves_pendingProjWF hA hvals hfreshLoan huniq hwf.pendingProjWF,
    hreorg.preserves_pendingProjSlotWF hwf.wf.uniqueLoanMut hwf.pendingProjSlotWF,
    hanr', hreorg.preserves_staticRegionsWFExt hwf.staticRegionsWF⟩

theorem reorg_dropStaticLoanMut_nested_sound {γt : LLBC.ThreadId} {M : CoPset}
    {bMap : Var → Option PL.BlockId} {qTargets : FracMap}
    {L_ext : Loan → Option LLBC.Loan} {S_ext : ShrCtx} {S_sym_ext : SymCtx} {ctx : NestedResCtx GF}
    {Ω : State} {ρ : SemEnv Eff}
    {A : RegionAbs} {ℓ : Loan} {τ : Ty} {pre suf : List Val}
    (hwf : NestedReorgBaseWF Ω ρ)
    (hA : Ω.findAbs? A.absId = some A)
    (hstatic : A.isStatic = Bool.true)
    (hvals : A.vals = pre ++ [.loanMut ℓ τ] ++ suf)
    (hnoBor : ¬ Ω.containsBorrowMut ℓ)
    (hfreshLoan : (Ω.updateAbsVals A.absId (pre ++ suf)).FreshLoan ℓ)
    (huniq : Ω.UniqueAbsAt A.absId) :
    ⊢ OwnStateNestedBaseFrameAt (GF := GF) γt M bMap qTargets L_ext S_ext ctx Ω ρ S_sym_ext -∗
      LLBC.Iris.LUpd γt M
        iprop(⌜NestedReorgBaseWF (Ω.updateAbsVals A.absId (pre ++ suf)) ρ⌝ ∗
          OwnStateNestedBaseFrameAt γt M bMap qTargets L_ext S_ext ctx
            (Ω.updateAbsVals A.absId (pre ++ suf)) ρ S_sym_ext) := by
  let Ω' := Ω.updateAbsVals A.absId (pre ++ suf)
  have hwf' := hwf.preserves_dropStaticLoanMut hA hstatic hvals hnoBor hfreshLoan huniq
  have hmemA : A ∈ Ω.abs := List.mem_of_find?_eq_some hA
  have hfind : ∀ ℓ', Ω'.findSharedLoanVal? ℓ' = Ω.findSharedLoanVal? ℓ' :=
    dropStaticLoanMut_findSharedLoanVal? hwf.uniqueLoanShr hA hvals huniq
  have hsub : ∀ v ∈ pre ++ suf, v ∈ A.vals := fun v hv => by
    rw [hvals]; rcases List.mem_append.mp hv with hp | hs
    · exact List.mem_append_left _ (List.mem_append_left _ hp)
    · exact List.mem_append_right _ hs
  have hA_lm : Ω.containsLoanMut ℓ := .inr ⟨A, hmemA, List.any_eq_true.mpr
    ⟨.loanMut ℓ τ, by rw [hvals]; exact List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self),
     by simp [Val.containsLoanMut]⟩⟩
  iintro Hframe
  dsimp only [OwnStateNestedBaseFrameAt]
  icases Hframe with ⟨%L, %S, %S_sym, %uMap, %fracsEnv, %loanFracsEnv, %fracsReq, %fracsOut,
    %f_pool, %ls_pool, %hExt, Hst⟩
  icases (OwnStateNested.updateAbsVals hmemA) $$ Hst with ⟨%edges, ⟨%hpure, %_⟩, HA, Hpool, Hclose⟩
  rcases hpure with ⟨_, _, _, _, hls, hcov, hpool_res, hshr_e, hshr_a,
    hqt, hS, hval, hagree, hL_ext, _, _⟩
  ihave HA' : OwnAbsEntryNested γt M L S S_sym ρ ctx (fracsReq A.absId) (fracsOut A.absId)
      { A with vals := pre ++ suf } (edgesExtraOuts edges A.absId) (edgesExtraIns edges A.absId)
      (edgesExtraShrOuts edges A.absId) (edgesExtraShrIns edges A.absId) $$ [HA]
  · irevert HA; dsimp only [OwnAbsEntryNested]
    have hs' : ({ A with vals := pre ++ suf } : RegionAbs).isStatic = Bool.true := hstatic
    rw [hstatic, hs']; simp only [↓reduceIte]
    iintro ⟨#Hag, %v_back, %hlook, %hq, %hf, %_, %heo, %hei, %heso, %hesi⟩
    isplitl []
    · iapply (TriplesAddrAgree.mono fun _ _ _ ⟨z, hz, hzt⟩ => ⟨z, hsub z hz, hzt⟩) $$ Hag
    iexists v_back; ipureintro
    exact ⟨hlook, hq, hf,
      hwf'.staticRegionsWF.staticWF_of_isStatic (List.mem_map.mpr ⟨A, hmemA, by simp⟩) hs',
      heo, hei, heso, hesi⟩
  have hreq_eq : (fun a => if a == A.absId then fracsReq A.absId else fracsReq a) = fracsReq :=
    funext fun a => by by_cases ha : a = A.absId <;> simp [ha]
  have hout_eq : (fun a => if a == A.absId then fracsOut A.absId else fracsOut a) = fracsOut :=
    funext fun a => by by_cases ha : a = A.absId <;> simp [ha]
  have hfold_eq : foldAbsFrac Ω'.abs
      (fun a => if a == A.absId then fracsOut A.absId else fracsOut a) =
      foldAbsFrac Ω.abs fracsOut := by
    rw [hout_eq]; exact foldAbsFrac_updateAbsVals fracsOut A.absId (pre ++ suf)
  have hcls_back : ∀ ℓ', Ω'.containsLoanShr ℓ' → Ω.containsLoanShr ℓ' := by
    rintro ℓ' (hE | ⟨B', hB', hc⟩)
    · exact .inl hE
    · obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hB'
      by_cases he : (B.absId == A.absId) = Bool.true
      · have hBA := State.eq_of_findAbs?_of_uniqueAbsAt hA huniq hB he; subst hBA
        simp only [he, ↓reduceIte, RegionAbs.containsLoanShr, List.any_eq_true] at hc
        obtain ⟨z, hz, hzc⟩ := hc
        exact .inr ⟨B, hB, List.any_eq_true.mpr ⟨z, hsub z hz, hzc⟩⟩
      · simp only [Bool.eq_false_iff.mpr he, Bool.false_eq_true, ↓reduceIte] at hc
        exact .inr ⟨B, hB, hc⟩
  ihave Hst' := Hclose $$ %(pre ++ suf) %(fracsReq A.absId) %(fracsOut A.absId) %f_pool %ls_pool
    %⟨by simp [hvals, List.flatMap_append, valAllSymBs],
      hls, hcov,
      fun ℓ' hc => hpool_res ℓ' (hcls_back ℓ' hc),
      fun ℓ' hex => by rw [hfold_eq]; exact hshr_e ℓ' hex,
      fun ℓ' B' hB' hc => by
        rw [hreq_eq, hfold_eq]
        dsimp only [Ω', State.updateAbsVals]
        obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hB'
        by_cases he : (B.absId == A.absId) = Bool.true
        · have hBA := State.eq_of_findAbs?_of_uniqueAbsAt hA huniq hB he; subst hBA
          simp only [he, ↓reduceIte, RegionAbs.containsLoanShr, List.any_eq_true] at hc ⊢
          obtain ⟨z, hz, hzc⟩ := hc
          exact hshr_a ℓ' B hB (List.any_eq_true.mpr ⟨z, hsub z hz, hzc⟩)
        · simp only [Bool.eq_false_iff.mpr he, Bool.false_eq_true, ↓reduceIte] at hc ⊢
          exact hshr_a ℓ' B hB hc,
      fun ℓ' q hq => by
        obtain ⟨hbr, hnoc, hft⟩ := hqt ℓ' q hq
        refine ⟨?_, fun hc => hnoc (hcls_back ℓ' hc), by rw [hfold_eq]; exact hft⟩
        rcases hbr with hE | ⟨B, hB, hc⟩
        · exact .inl hE
        · refine .inr ⟨_, List.mem_map_of_mem hB, ?_⟩
          by_cases he : (B.absId == A.absId) = Bool.true
          · have hBA := State.eq_of_findAbs?_of_uniqueAbsAt hA huniq hB he; subst hBA
            simp only [he, ↓reduceIte, RegionAbs.containsBorrowShrRes, List.any_eq_true] at hc ⊢
            obtain ⟨z, hz, hzc⟩ := hc
            rw [hvals] at hz; rcases List.mem_append.mp hz with hpre | hs
            · rcases List.mem_append.mp hpre with hp | hmid
              · exact ⟨z, List.mem_append_left _ hp, hzc⟩
              · rw [List.mem_singleton.mp hmid] at hzc; cases hzc
            · exact ⟨z, List.mem_append_right _ hs, hzc⟩
          · simp [Bool.eq_false_iff.mpr he, hc],
      fun ℓ' hs => by rw [hfold_eq] at hs; exact hS ℓ' hs,
      fun ℓ' v_shr hf' => by rw [hfind ℓ'] at hf'; exact hval ℓ' v_shr hf',
      hagree.congr_state (fun ℓ' _ _ => hfind ℓ') (fun ℓ' _ => hfind ℓ'),
      fun ℓ' ℓ_pl hLe => by
        obtain ⟨hcl, hnls, hnlm, _⟩ := hL_ext ℓ' ℓ_pl hLe
        have hne_ℓ : ℓ' ≠ ℓ := fun he => hnlm (he ▸ hA_lm)
        refine ⟨?_, Bool.eq_false_iff.mpr fun hc => hnls (.inr ⟨A, hmemA, ?_⟩),
          Bool.eq_false_iff.mpr fun hc => hnlm (.inr ⟨A, hmemA, ?_⟩)⟩
        · rcases hcl with hE | ⟨B, hB, hc⟩
          · exact .inl hE
          · refine .inr ⟨_, List.mem_map_of_mem hB, ?_⟩
            by_cases he : (B.absId == A.absId) = Bool.true
            · have hBA := State.eq_of_findAbs?_of_uniqueAbsAt hA huniq hB he; subst hBA
              simp only [he, ↓reduceIte, RegionAbs.containsLoan, RegionAbs.containsValsLoan,
                Bool.or_eq_true, List.any_eq_true] at hc ⊢
              rcases hc with ⟨z, hz, hzc⟩ | hp
              · rw [hvals] at hz; rcases List.mem_append.mp hz with hpre | hs
                · rcases List.mem_append.mp hpre with hp₀ | hmid
                  · exact .inl ⟨z, List.mem_append_left _ hp₀, hzc⟩
                  · rw [List.mem_singleton.mp hmid] at hzc
                    simp [Val.containsLoan, beq_false_of_ne hne_ℓ] at hzc
                · exact .inl ⟨z, List.mem_append_right _ hs, hzc⟩
              · exact .inr hp
            · simp [Bool.eq_false_iff.mpr he, hc]
        · obtain ⟨z, hz, hzc⟩ := List.any_eq_true.mp hc
          exact List.any_eq_true.mpr ⟨z, hsub z hz, hzc⟩
        · obtain ⟨z, hz, hzc⟩ := List.any_eq_true.mp hc
          exact List.any_eq_true.mpr ⟨z, hsub z hz, hzc⟩⟩ HA' Hpool
  iapply LLBC.Iris.LUpd_intro
  isplitl []; · ipureintro; exact hwf'
  iexists L, S, S_sym, uMap, fracsEnv, loanFracsEnv, _, _, f_pool, ls_pool
  isplitl []
  · ipureintro
    exact ExtSymCtxPin.of_updateAbsVals_sub_sym hExt fun σ ⟨v, hv, hvc⟩ =>
      .inr ⟨A, hmemA, List.any_eq_true.mpr ⟨v, hsub v hv, hvc⟩⟩
  · iexact Hst'

/-! ## Section 3: `ReorgITreeM.freezeStatic` -/

theorem NestedReorgBaseWF.preserves_freezeStatic {Ω Ω₁ : State} {ρ : SemEnv Eff}
    {h_bor : Hole} {ℓ_leak ℓ_s : Loan} {v_plain : Val}
    {A : RegionAbs} {τ : Ty} {pre suf : List Val}
    (hwf : NestedReorgBaseWF Ω ρ)
    (hlook : Ω.lookup h_bor = some (.borrowMut ℓ_leak (.loanShr ℓ_s v_plain)))
    (hnotInBor : h_bor.insideBorrowedValue = Bool.false)
    (hnotInAbs : h_bor.insideAbs = Bool.false)
    (hplainTy : v_plain.hasPlainTy τ = Bool.true)
    (hupd : Ω.update h_bor (.bot (.refMut 0 v_plain.ty)) = some Ω₁)
    (hnoBorMut : ¬ Ω₁.containsBorrowMut ℓ_leak)
    (hA : Ω₁.findAbs? A.absId = some A)
    (hstatic : A.isStatic = Bool.true)
    (hvals : A.vals = pre ++ [.loanMut ℓ_leak τ] ++ suf)
    (hnoBor : τ.hasBorrows = Bool.false)
    (hnr : τ.noRawPtrRegions = Bool.true)
    (huniq : Ω₁.UniqueAbsAt A.absId)
    (hfreshLeak : (Ω₁.updateAbsVals A.absId (pre ++ suf)).FreshLoan ℓ_leak)
    (hnoBorRes : ¬ Ω₁.containsBorrowRes ℓ_s) :
    NestedReorgBaseWF (Ω₁.updateAbsVals A.absId (pre ++ [.loanShr ℓ_s v_plain] ++ suf)) ρ := by
  let Ω' := Ω₁.updateAbsVals A.absId (pre ++ [.loanShr ℓ_s v_plain] ++ suf)
  have hplain : v_plain.isPlainVal = Bool.true := Val.isPlainVal_of_hasPlainTy hplainTy
  have hreorg : ReorgITreeM (E := Eff) (R := PUnit) .llbcSharp Ω Ω' (fun _ => .panic) (fun _ => .panic) :=
    .freezeStatic hlook hnotInBor hnotInAbs hplainTy hupd hnoBorMut hA hstatic
      hvals hnoBor hnr huniq hfreshLeak hnoBorRes
  have hbase := freezeStatic_preserves_baseWF hlook hnotInBor hnotInAbs hplainTy hupd hA hvals huniq
  have hpwf' := PartialStateWF.of_baseWF_bundle hwf.wf hbase
  have hclean' := hbase.2.2.2.2.2.2.2.2.1 hwf.loanShrClean
  have hu' := hbase.2.2.2.2.2.2.2.2.2 hwf.uniqueLoanShr
  obtain ⟨hebl', hshr'⟩ := hreorg.preserves_borrowsHaveLoan hwf.uniqueLoanShr
    hwf.envBorrowsHaveLoan hwf.sharedLoansBorrowsHaveLoan
  obtain ⟨id₀, v_r, v_r', _, hget, _, hvu, hΩ₁_eq⟩ :=
    id_lookup_update_of_insideAbs_false hnotInAbs hlook hupd
  have habs₁ : Ω₁.abs = Ω.abs := State.update_abs_eq_of_not_insideAbs hnotInAbs hupd
  have hsub_old : ∀ v ∈ pre ++ suf, v ∈ A.vals := fun v hv => by
    rw [hvals]; rcases List.mem_append.mp hv with hp | hs
    · exact List.mem_append_left _ (List.mem_append_left _ hp)
    · exact List.mem_append_right _ hs
  have hsym' : StateSymWT Ω' ρ := fun σ τ' hc => by
    apply hwf.symWT σ τ'
    rcases hc with ⟨id', w', hg', hwc⟩ | ⟨B', hB', w, hw, hwc⟩
    · rw [show Ω'.get? id' = Ω₁.get? id' from rfl, hΩ₁_eq] at hg'
      by_cases hid' : id' = id₀
      · subst hid'; rw [State.set_self] at hg'; cases hg'
        exact .inl ⟨id', v_r, hget, valContainsSymWithTy_of_update_bot_static hvu hwc⟩
      · rw [State.set_ne _ _ hid'] at hg'; exact .inl ⟨id', w', hg', hwc⟩
    · obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hB'
      by_cases he : (B.absId == A.absId) = Bool.true
      · have hBA := State.eq_of_findAbs?_of_uniqueAbsAt hA huniq hB he; subst hBA
        simp only [he, ↓reduceIte] at hw
        rcases List.mem_append.mp hw with hpre | hs
        · rcases List.mem_append.mp hpre with hp | hmid
          · exact .inr ⟨B, habs₁ ▸ hB, w, hsub_old w (List.mem_append_left _ hp), hwc⟩
          · rw [List.mem_singleton.mp hmid] at hwc
            exact stateContainsSymWithTy_of_lookup hlook (by simpa [valContainsSymWithTy] using hwc)
        · exact .inr ⟨B, habs₁ ▸ hB, w, hsub_old w (List.mem_append_right _ hs), hwc⟩
      · simp only [Bool.eq_false_iff.mpr he, Bool.false_eq_true, ↓reduceIte] at hw
        exact .inr ⟨B, habs₁ ▸ hB, w, hw, hwc⟩
  have hproj₁ : StateProjWF Ω₁ :=
    hwf.projWF.of_projs_preserved (by rw [habs₁])
      (fun B hB => hwf.projWF.inSlotNodup B (habs₁ ▸ hB))
      (fun B hB => hwf.projWF.outSlotNodup B (habs₁ ▸ hB))
      (fun σ hm => by
        rcases mem_stateValSymBs_of_update hwf.wf.allUniqueAbs hupd hm with h₀ | hbot
        · exact h₀
        · simp [valAllSymBs] at hbot)
      (stateContainsSymBWithTy_iff_of_env_update_noSymB hlook hnotInAbs hupd
        (fun σ' τ' => by simpa [valContainsSymBWithTy] using valContainsSymBWithTy_false_of_isPlainVal hplain σ' τ')
        (fun _ _ => rfl))
  have hprojs_map : Ω'.abs.map (fun B => (B.absId, B.projs)) = Ω₁.abs.map (fun B => (B.absId, B.projs)) := by
    dsimp only [Ω', State.updateAbsVals]; rw [List.map_map]
    exact List.map_congr_left fun B _ => by dsimp only [Function.comp]; split <;> rfl
  have hproj' : StateProjWF Ω' := by
    refine hproj₁.of_projs_preserved hprojs_map ?_ ?_ ?_ ?_
    · intro B' hB'
      obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hB'
      by_cases he : (B.absId == A.absId) = Bool.true
      · have hBA := State.eq_of_findAbs?_of_uniqueAbsAt hA huniq hB he; subst hBA
        simp only [he, ↓reduceIte]
        have hinB := hproj₁.inSlotNodup B hB
        have hsub_in : ({ B with vals := pre ++ [.loanShr ℓ_s v_plain] ++ suf } : RegionAbs).inSlotData.Sublist B.inSlotData := by
          dsimp only [RegionAbs.inSlotData, RegionAbs.loansMutData, RegionAbs.projLoansData]
          rw [hvals]
          simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
            Val.activeLoansMutData, activeLoansMutData_eq_nil_of_isPlainVal hplain,
            List.append_nil, List.map_append]
          exact (sublist_drop_mid _ _ _).append_right _
        exact hsub_in.nodup hinB
      · simp only [Bool.eq_false_iff.mpr he, Bool.false_eq_true, ↓reduceIte]
        exact hproj₁.inSlotNodup B hB
    · intro B' hB'
      obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hB'
      by_cases he : (B.absId == A.absId) = Bool.true
      · have hBA := State.eq_of_findAbs?_of_uniqueAbsAt hA huniq hB he; subst hBA
        simp only [he, ↓reduceIte]
        have hout_eq : ({ B with vals := pre ++ [.loanShr ℓ_s v_plain] ++ suf } : RegionAbs).outSlotData = B.outSlotData := by
          simp [RegionAbs.outSlotData, RegionAbs.borrowsMutData, RegionAbs.projBorrowsData,
            hvals, List.flatMap_append, Val.activeBorrowsMutData, activeBorrowsMutData_eq_nil_of_isPlainVal hplain]
        rw [hout_eq]; exact hproj₁.outSlotNodup B hB
      · simp only [Bool.eq_false_iff.mpr he, Bool.false_eq_true, ↓reduceIte]
        exact hproj₁.outSlotNodup B hB
    · intro σ hm
      dsimp only [stateValSymBs, Ω', State.updateAbsVals] at hm
      rcases List.mem_append.mp hm with he | ha
      · exact List.mem_append_left _ he
      · obtain ⟨B', hB', hB'm⟩ := List.mem_flatMap.mp ha
        obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hB'
        obtain ⟨v, hv, hvm⟩ := List.mem_flatMap.mp hB'm
        refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨B, hB, List.mem_flatMap.mpr ?_⟩)
        by_cases he : (B.absId == A.absId) = Bool.true
        · have hBA := State.eq_of_findAbs?_of_uniqueAbsAt hA huniq hB he; subst hBA
          simp only [he, ↓reduceIte] at hv
          rcases List.mem_append.mp hv with hpre | hs
          · rcases List.mem_append.mp hpre with hp | hmid
            · exact ⟨v, hsub_old v (List.mem_append_left _ hp), hvm⟩
            · rw [List.mem_singleton.mp hmid] at hvm
              simp [valAllSymBs, valAllSymBs_eq_nil_of_isPlainVal hplain] at hvm
          · exact ⟨v, hsub_old v (List.mem_append_right _ hs), hvm⟩
        · simp only [Bool.eq_false_iff.mpr he, Bool.false_eq_true, ↓reduceIte] at hv; exact ⟨v, hv, hvm⟩
    · intro σ τ'; constructor
      · rintro (hE | ⟨B', hB', v, hv, hcv⟩)
        · exact .inl hE
        · obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hB'
          by_cases he : (B.absId == A.absId) = Bool.true
          · have hBA := State.eq_of_findAbs?_of_uniqueAbsAt hA huniq hB he; subst hBA
            simp only [he, ↓reduceIte] at hv
            rcases List.mem_append.mp hv with hpre | hs
            · rcases List.mem_append.mp hpre with hp | hmid
              · exact .inr ⟨B, hB, v, hsub_old v (List.mem_append_left _ hp), hcv⟩
              · rw [List.mem_singleton.mp hmid] at hcv
                simp [valContainsSymBWithTy, valContainsSymBWithTy_false_of_isPlainVal hplain] at hcv
            · exact .inr ⟨B, hB, v, hsub_old v (List.mem_append_right _ hs), hcv⟩
          · simp only [Bool.eq_false_iff.mpr he, Bool.false_eq_true, ↓reduceIte] at hv
            exact .inr ⟨B, hB, v, hv, hcv⟩
      · rintro (hE | ⟨B, hB, v, hv, hcv⟩)
        · exact .inl hE
        · refine .inr ⟨_, List.mem_map_of_mem hB, v, ?_, hcv⟩
          by_cases he : (B.absId == A.absId) = Bool.true
          · have hBA := State.eq_of_findAbs?_of_uniqueAbsAt hA huniq hB he; subst hBA
            simp only [he, ↓reduceIte]
            rw [hvals] at hv; rcases List.mem_append.mp hv with hpre | hs
            · rcases List.mem_append.mp hpre with hp | hmid
              · exact List.mem_append_left _ (List.mem_append_left _ hp)
              · rw [List.mem_singleton.mp hmid] at hcv; cases hcv
            · exact List.mem_append_right _ hs
          · simp only [Bool.eq_false_iff.mpr he, Bool.false_eq_true, ↓reduceIte]; exact hv
  have hanr' : ∀ B' ∈ Ω'.abs, ∀ w ∈ B'.vals, absValNoNestedRef w = Bool.true := by
    intro B' hB' w hw
    obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hB'
    by_cases he : (B.absId == A.absId) = Bool.true
    · have hBA := State.eq_of_findAbs?_of_uniqueAbsAt hA huniq hB he; subst hBA
      simp only [he, ↓reduceIte] at hw
      rcases List.mem_append.mp hw with hpre | hs
      · rcases List.mem_append.mp hpre with hp | hmid
        · exact hwf.absNoNestedRef B (habs₁ ▸ hB) w (hsub_old w (List.mem_append_left _ hp))
        · rw [List.mem_singleton.mp hmid]
          simpa [absValNoNestedRef] using absValNoNestedRef_of_isPlainVal hplain
      · exact hwf.absNoNestedRef B (habs₁ ▸ hB) w (hsub_old w (List.mem_append_right _ hs))
    · simp only [Bool.eq_false_iff.mpr he, Bool.false_eq_true, ↓reduceIte] at hw
      exact hwf.absNoNestedRef B (habs₁ ▸ hB) w hw
  exact ⟨hpwf', hu', hclean', hebl', hshr', hsym', hproj',
    hreorg.preserves_waitsOnWF hwf.waitsOnWF,
    freezeStatic_preserves_pendingProjWF hlook hnotInAbs hplainTy hupd hA hvals huniq hfreshLeak hwf.pendingProjWF,
    hreorg.preserves_pendingProjSlotWF hwf.wf.uniqueLoanMut hwf.pendingProjSlotWF,
    hanr', hreorg.preserves_staticRegionsWFExt hwf.staticRegionsWF⟩

theorem reorg_freezeStatic_nested_sound {γt : LLBC.ThreadId} {M : CoPset}
    {bMap : Var → Option PL.BlockId} {qTargets : FracMap}
    {L_ext : Loan → Option LLBC.Loan} {S_ext : ShrCtx} {S_sym_ext : SymCtx} {ctx : NestedResCtx GF}
    {Ω Ω₁ : State} {ρ : SemEnv Eff}
    {h_bor : Hole} {ℓ_leak ℓ_s : Loan} {v_plain : Val}
    {A : RegionAbs} {τ : Ty} {pre suf : List Val}
    (hwf : NestedReorgBaseWF Ω ρ)
    (hlook : Ω.lookup h_bor = some (.borrowMut ℓ_leak (.loanShr ℓ_s v_plain)))
    (hnotInBor : h_bor.insideBorrowedValue = Bool.false)
    (hnotInAbs : h_bor.insideAbs = Bool.false)
    (hplainTy : v_plain.hasPlainTy τ = Bool.true)
    (hupd : Ω.update h_bor (.bot (.refMut 0 v_plain.ty)) = some Ω₁)
    (hnoBorMut : ¬ Ω₁.containsBorrowMut ℓ_leak)
    (hA : Ω₁.findAbs? A.absId = some A)
    (hstatic : A.isStatic = Bool.true)
    (hvals : A.vals = pre ++ [.loanMut ℓ_leak τ] ++ suf)
    (hnoBor : τ.hasBorrows = Bool.false)
    (hnr : τ.noRawPtrRegions = Bool.true)
    (huniq : Ω₁.UniqueAbsAt A.absId)
    (hfreshLeak : (Ω₁.updateAbsVals A.absId (pre ++ suf)).FreshLoan ℓ_leak)
    (hnoBorRes : ¬ Ω₁.containsBorrowRes ℓ_s) :
    ⊢ OwnStateNestedBaseFrameAt (GF := GF) γt M bMap qTargets L_ext S_ext ctx Ω ρ S_sym_ext -∗
      LLBC.Iris.LUpd γt M
        iprop(⌜NestedReorgBaseWF (Ω₁.updateAbsVals A.absId (pre ++ [.loanShr ℓ_s v_plain] ++ suf)) ρ⌝ ∗
          OwnStateNestedBaseFrameAt γt M bMap qTargets L_ext S_ext ctx
            (Ω₁.updateAbsVals A.absId (pre ++ [.loanShr ℓ_s v_plain] ++ suf)) ρ S_sym_ext) := by
  have hplain : v_plain.isPlainVal = Bool.true := Val.isPlainVal_of_hasPlainTy hplainTy
  have hwf' := hwf.preserves_freezeStatic hlook hnotInBor hnotInAbs hplainTy hupd hnoBorMut
    hA hstatic hvals hnoBor hnr huniq hfreshLeak hnoBorRes
  have hfind : ∀ ℓ',
      (Ω₁.updateAbsVals A.absId (pre ++ [.loanShr ℓ_s v_plain] ++ suf)).findSharedLoanVal? ℓ' =
        Ω.findSharedLoanVal? ℓ' :=
    freezeStatic_findSharedLoanVal? hwf.wf.allUniqueAbs hwf.uniqueLoanShr hlook hnotInBor hnotInAbs
      hplainTy hupd hA hvals huniq
  obtain ⟨id, v_root, v_root', _, hget, hvl, hvu, hΩ₁_eq⟩ :=
    id_lookup_update_of_insideAbs_false hnotInAbs hlook hupd
  subst hΩ₁_eq
  let vals' := pre ++ [.loanShr ℓ_s v_plain] ++ suf
  let Ω' := (Ω.set id v_root').updateAbsVals A.absId vals'
  have hA₀ : Ω.findAbs? A.absId = some A := hA
  have huniq₀ : Ω.UniqueAbsAt A.absId := huniq
  have hmemA : A ∈ Ω.abs := List.mem_of_find?_eq_some hA₀
  have hsub_old : ∀ v ∈ pre ++ suf, v ∈ A.vals := fun v hv => by
    rw [hvals]; rcases List.mem_append.mp hv with hp | hs
    · exact List.mem_append_left _ (List.mem_append_left _ hp)
    · exact List.mem_append_right _ hs
  have hns : h_bor.insideSharedValue = Bool.false :=
    insideSharedValue_false_of_insideBorrowedValue_false hnotInBor
  have hns_vh_s : (holeToValHole h_bor).insideSharedValue = Bool.false := by
    rw [holeToValHole_insideSharedValue]; exact hns
  have hns_vh : (toLLBCValHole (holeToValHole h_bor)).insideSharedValue = Bool.false := by
    rw [insideSharedValue_toLLBCValHole]; exact hns_vh_s
  have hΩ_ls : Ω.containsLoanShr ℓ_s :=
    (State.containsLoanShr_iff_anyValTree Ω ℓ_s).mpr
      (State.AnyValTree.of_lookup hlook (by simp [Val.treeSum, fLoanShr]))
  have hΩ_lm : Ω.containsLoanMut ℓ_leak :=
    .inr ⟨A, hmemA, List.any_eq_true.mpr
      ⟨.loanMut ℓ_leak τ, by rw [hvals]; exact List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self),
       by simp [Val.containsLoanMut]⟩⟩
  have h_nb_u : ∀ ℓ', (Val.borrowMut ℓ_leak (.loanShr ℓ_s v_plain)).containsBorrowShrRes ℓ' = Bool.false := fun ℓ' => by
    have h1 := Val.containsLoan_false_of_isPlainVal hplain ℓ'
    cases hc : v_plain.containsBorrowShrRes ℓ' with
    | false => exact hc
    | true => rw [Val.containsBorrowShrRes_imp_containsLoan hc] at h1; cases h1
  have h_nl_u_ne : ∀ ℓ', ℓ' ≠ ℓ_s → (Val.borrowMut ℓ_leak (.loanShr ℓ_s v_plain)).containsLoanShr ℓ' = Bool.false :=
    fun ℓ' hne => by
      have h1 := Val.containsLoan_false_of_isPlainVal hplain ℓ'
      have hv_f : v_plain.containsLoanShr ℓ' = Bool.false := by
        cases hc : v_plain.containsLoanShr ℓ' with
        | false => rfl
        | true => rw [Val.containsLoan_of_containsLoanShr hc] at h1; cases h1
      simp [Val.containsLoanShr, beq_false_of_ne hne, hv_f]
  iintro Hframe
  icases OwnStateNestedBaseFrameAt.destr $$ Hframe with
    ⟨%L, %S, %S_sym, %uMap, %fracsEnv, %loanFracsEnv, %fracsReq, %fracsOut,
      %f_pool, %ls_pool, %edges, %hExt, ⟨%hpure, %hedges⟩, Henv, Habs, Hpool, Hsb⟩
  rcases hpure with ⟨hnd, hsb_nd, hsb_dom, hproj_dom, hls, hcov, hpool_res, hshr_e, hshr_a,
    hqt, hS, hval, hagree, hL_ext, hS_ext, hdag⟩
  -- 1. Detach & drop `.borrowMut ℓ_leak` at `id ∈ Ω.env`
  icases (BI.BigSepM.bigSepM_delete (M := LLBCSharp.StateF) hget).1 $$ Henv with ⟨Hid, Hrest⟩
  icases OwnIdEntry.lookup_acc hvl hns_vh_s $$ Hid with
    ⟨%v_llbc, %hv_root, %u_llbc, %hu, %f_u, %f_ctx, %fl_u, %fl_ctx, %loc?,
     ⟨%_, %_, %hρ_root, %hvl_llbc, %hhl_hv, %hf_id, %hfl_id, %hno_loc⟩, Hpt, Hu, Hclose_id⟩
  ihave %hp_u :
      ⌜(∃ v_in_llbc, u_llbc = .borrowMut (L ℓ_leak) v_in_llbc) ∧
        f_u = FracMap.empty ∧ (∀ ℓ', ℓ' ≠ ℓ_s → fl_u ℓ' = none)⌝ $$ [Hu]
  · have hfb : OwnValLoanFrac (GF := GF) γt L S ρ.vars f_u fl_u
        (.borrowMut ℓ_leak (.loanShr ℓ_s v_plain)) u_llbc hu S_sym ⊢ ⌜∀ ℓ', f_u ℓ' = none⌝ :=
      pure_forall_entails fun ℓ' =>
        OwnValLoanFrac.frac_bor_eq_none_of_not_containsBorrowShrRes (by
          rw [valContainsBorrowShrRes_eq]; exact h_nb_u ℓ')
    have hfl' : OwnValLoanFrac (GF := GF) γt L S ρ.vars f_u fl_u
        (.borrowMut ℓ_leak (.loanShr ℓ_s v_plain)) u_llbc hu S_sym ⊢ ⌜∀ ℓ', ℓ' ≠ ℓ_s → fl_u ℓ' = none⌝ := by
      refine pure_forall_entails fun ℓ' => ?_
      by_cases hne : ℓ' = ℓ_s
      · subst hne; exact BI.pure_intro fun h => False.elim (h rfl)
      · exact (OwnValLoanFrac.frac_loan_eq_none_of_not_containsLoanShr (h_nl_u_ne ℓ' hne)).trans
          (BI.pure_mono fun h _ => h)
    icases ((BI.and_intro .rfl (BI.and_intro hfb hfl')).trans BI.persistent_and_sep_mp) $$ Hu with
      ⟨Hu, %hf_n, %hfl_n⟩
    dsimp only [OwnValLoanFrac]
    icases Hu with ⟨%v_in, %heq, _⟩
    ipureintro
    exact ⟨⟨v_in, heq⟩, funext hf_n, hfl_n⟩
  rcases hp_u with ⟨⟨v_in_llbc, hu_eq⟩, hf_u_emp, hfl_u_ne⟩
  subst hu_eq
  have hsz_bot : (toLLBCTy (.refMut 0 v_plain.ty)).sizeof = 1 := by rw [sizeof_toLLBCTy]; rfl
  have hupd_pair : v_root.update (holeToValHole h_bor) (.bot (.refMut 0 v_plain.ty)) = some v_root' ∧
      (loc? = none → valHasNoBorrowMutAndLoans v_root' = Bool.true) :=
    ⟨hvu, fun hnone => valHasNoBorrowMutAndLoans_of_update (hno_loc hnone) rfl hvu⟩
  ihave Hbot_f := OwnValLoanFrac.of_bot (GF := GF) (γt := γt) (L := L) (S := S)
    (ρ := ρ.vars) (.refMut 0 v_plain.ty) hu (S_sym := S_sym)
  icases Hclose_id $$ %(.bot (.refMut 0 v_plain.ty)) %(.bot (toLLBCTy (.refMut 0 v_plain.ty)))
      %hu %FracMap.empty %FracMap.empty %v_root' %hupd_pair Hbot_f with
    ⟨%v_llbc', %hv', ⟨%hvl_upd, %hhl_upd⟩, Hre_id⟩
  have hv'_eq : hv' = hv_root :=
    (Option.some.inj ((dataValUpdate?_self hv_root (holeToValHole h_bor) hhl_hv).symm.trans hhl_upd)).symm
  ihave Hpt' : LLBC.Iris.LUpd γt M (optPointsToLoc (GF := GF) γt loc? v_llbc') $$ [Hpt]
  · cases loc? with
    | none => dsimp only [optPointsToLoc]; iapply LLBC.Iris.LUpd_intro; ipureintro; trivial
    | some loc =>
      dsimp only [optPointsToLoc]
      ihave Hdet := LLBC.Iris.reorg_detachMutBorrow hvl_llbc hvl_upd hsz_bot hns_vh $$ Hpt
      imod Hdet with ⟨Hpt_loc, _Hmut⟩
      iapply LLBC.Iris.LUpd_intro; iexact Hpt_loc
  imod Hpt' with Hpt''
  have hρ_root' : v_root'.isBot = Bool.false → ρ.vars.lookup? (identKey id) = some hv' := fun hb => by
    have hvr_nb : v_root.isBot = Bool.false := by
      rcases Hole.ValHole.cases_head (holeToValHole h_bor) with hh | ⟨δ₀, _, hh⟩
      · rw [hh] at hvu; cases hvu; cases hb
      · rw [hh, Val.update_prepend] at hvu
        cases v_root with
        | bot _ => cases δ₀ <;> simp at hvu
        | _ => rfl
    rw [hv'_eq]; exact hρ_root hvr_nb
  ihave Hid' := Hre_id $$ Hpt'' %hρ_root'
  let loanFracsEnv' : Ident → FracMap := fun id' => if id' == id then fl_ctx else loanFracsEnv id'
  ihave Hid'' : OwnIdEntry (GF := GF) γt L S S_sym ρ.vars uMap bMap fracsEnv loanFracsEnv' id v_root' $$ [Hid']
  · iapply (OwnIdEntry.congr_frac (by simp [hf_id, hf_u_emp, FracMap.empty_add])
      (by simp [loanFracsEnv', FracMap.empty_add])) $$ Hid'
  ihave Hrest' : ([∗map] id' ↦ u' ∈ Iris.Std.PartialMap.delete (M := LLBCSharp.StateF) Ω.env id,
      OwnIdEntry (GF := GF) γt L S S_sym ρ.vars uMap bMap fracsEnv loanFracsEnv' id' u') $$ [Hrest]
  · iapply (BI.BigSepM.bigSepM_mono fun {id' u'} hdel => by
      rw [Iris.Std.LawfulPartialMap.get?_delete (M := LLBCSharp.StateF)] at hdel
      split at hdel
      · cases hdel
      · rename_i hne
        exact OwnIdEntry.congr_frac rfl (by simp [loanFracsEnv', Ne.symm hne])) $$ Hrest
  ihave Henv' := (BI.BigSepM.bigSepM_insert_delete (M := LLBCSharp.StateF)
    (m := Ω.env) (i := id) (x := v_root')).2 $$ [Hid'' Hrest']
  · iframe Hid'' Hrest'
  -- 2. Replace `.loanMut ℓ_leak τ` in `A_static.vals` with `.loanShr ℓ_s v_plain`
  icases (OwnAbsListNested.focus_abs hnd hmemA).mp $$ Habs with ⟨HA, Habs_rem⟩
  ihave ⟨HA', %hq_req_A⟩ : (OwnAbsEntryNested γt M L S S_sym ρ ctx (fracsReq A.absId) (fracsOut A.absId)
      { A with vals := vals' } (edgesExtraOuts edges A.absId) (edgesExtraIns edges A.absId)
      (edgesExtraShrOuts edges A.absId) (edgesExtraShrIns edges A.absId) ∗
      ⌜∀ ℓ', fracsReq A.absId ℓ' = none⌝) $$ [HA]
  · irevert HA; dsimp only [OwnAbsEntryNested]
    have hs' : ({ A with vals := vals' } : RegionAbs).isStatic = Bool.true := hstatic
    rw [hstatic, hs']; simp only [↓reduceIte]
    iintro ⟨#Hag, %v_back, %hlookA, %hq, %hf, %_, %heo, %hei, %heso, %hesi⟩
    isplitl []
    · isplitl []
      · iapply (TriplesAddrAgree.mono fun ℓ_o p ℓ_i ⟨z, hz, hzt⟩ => by
          rcases List.mem_append.mp hz with hpre | hs
          · rcases List.mem_append.mp hpre with hp | hmid
            · exact ⟨z, hsub_old z (List.mem_append_left _ hp), hzt⟩
            · rw [List.mem_singleton.mp hmid] at hzt
              exact False.elim (valShrTriples_loanShr_plain_false hplain ℓ_o p ℓ_i hzt)
          · exact ⟨z, hsub_old z (List.mem_append_right _ hs), hzt⟩) $$ Hag
      · iexists v_back; ipureintro
        exact ⟨hlookA, hq, hf,
          hwf'.staticRegionsWF.staticWF_of_isStatic (List.mem_map.mpr ⟨A, hmemA, by simp [vals']⟩) hs',
          heo, hei, heso, hesi⟩
    · ipureintro; exact hq
  ihave Habs' : OwnAbsListNested γt M L S S_sym ρ ctx fracsReq fracsOut Ω'.abs
      (edgesExtraOuts edges) (edgesExtraIns edges)
      (edgesExtraShrOuts edges) (edgesExtraShrIns edges) $$ [HA' Habs_rem]
  · dsimp only [Ω', State.updateAbsVals, State.set_abs]
    iapply (OwnAbsListNested.updateAbsVals hnd hmemA).mpr
    iframe HA' Habs_rem
  have hsb_v_perm : (valAllSymBs v_root').Perm (valAllSymBs v_root) := by
    have h := valAllSymBs_update_perm hvl hvu
    simpa [valAllSymBs, valAllSymBs_eq_nil_of_isPlainVal hplain] using h
  have hsb_abs_eq : Ω'.abs.flatMap (fun B => B.vals.flatMap valAllSymBs) =
      Ω.abs.flatMap (fun B => B.vals.flatMap valAllSymBs) := by
    dsimp only [Ω', State.updateAbsVals, State.set_abs]
    rw [List.flatMap_map]
    have hflat_congr : ∀ {xs : List RegionAbs} {f g : RegionAbs → List SymId},
        (∀ B ∈ xs, f B = g B) → xs.flatMap f = xs.flatMap g := by
      intro xs f g h; induction xs with
      | nil => rfl
      | cons B Bs ih => simp [List.flatMap_cons, h B List.mem_cons_self, ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]
    refine hflat_congr fun B hB => ?_
    by_cases he : (B.absId == A.absId) = Bool.true
    · have hBA := State.eq_of_findAbs?_of_uniqueAbsAt hA₀ huniq₀ hB he; subst hBA
      simp [vals', hvals, List.flatMap_append, valAllSymBs, valAllSymBs_eq_nil_of_isPlainVal hplain]
    · simp [Bool.eq_false_iff.mpr he]
  have hsb_perm : (stateValSymBs Ω').Perm (stateValSymBs Ω) := by
    dsimp only [stateValSymBs]
    rw [hsb_abs_eq]
    dsimp only [Ω', State.updateAbsVals, State.set]
    exact ((stateEnvSymBs_insert_delete.trans (hsb_v_perm.append_right _)).trans
      (stateEnvSymBs_delete hget).symm).append_right _
  ihave Hsb' : symRawShrBagOf (GF := GF) γt S_sym (stateValSymBs Ω') $$ [Hsb]
  · iapply (symRawShrBagOf_perm hsb_perm.symm) $$ Hsb
  have hfold_e : foldEnvFrac Ω'.env fracsEnv = foldEnvFrac Ω.env fracsEnv := by
    have hfeq : (fun id' => if id' == id then fracsEnv id else fracsEnv id') = fracsEnv :=
      funext fun id' => by by_cases he : id' = id <;> simp [he]
    dsimp only [Ω', State.updateAbsVals]
    have h1 := foldEnvFrac_set_of_some fracsEnv (fracsEnv id) hget (w := v_root')
    rw [hfeq] at h1; exact h1.trans (foldEnvFrac_delete fracsEnv hget).symm
  have hfold_a : foldAbsFrac Ω'.abs fracsOut = foldAbsFrac Ω.abs fracsOut :=
    foldAbsFrac_updateAbsVals fracsOut A.absId vals'
  have hfold_l_ne : ∀ ℓ', ℓ' ≠ ℓ_s → foldEnvFrac Ω'.env loanFracsEnv' ℓ' = foldEnvFrac Ω.env loanFracsEnv ℓ' :=
    fun ℓ' hne => by
      dsimp only [Ω', State.updateAbsVals, State.set]
      rw [foldEnvFrac_set_of_some loanFracsEnv fl_ctx hget, foldEnvFrac_delete loanFracsEnv hget]
      simp [FracMap.add_apply, hfl_id, hfl_u_ne ℓ' hne, optQpAdd]
  have hcls_back : ∀ ℓ', Ω'.containsLoanShr ℓ' → Ω.containsLoanShr ℓ' := by
    rintro ℓ' (⟨id', u', hg, hcs⟩ | ⟨B', hB', hc⟩)
    · change (Ω.set id v_root').get? id' = some u' at hg
      by_cases hid' : id' = id
      · subst hid'; rw [State.set_self] at hg; cases hg
        rcases containsLoanShr_of_val_update hvu hcs with h0 | hbot
        · exact .inl ⟨id', v_root, hget, h0⟩
        · cases hbot
      · rw [State.set_ne _ _ hid'] at hg; exact .inl ⟨id', u', hg, hcs⟩
    · obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hB'
      by_cases he : (B.absId == A.absId) = Bool.true
      · have hBA := State.eq_of_findAbs?_of_uniqueAbsAt hA₀ huniq₀ hB he; subst hBA
        simp only [he, ↓reduceIte, RegionAbs.containsLoanShr, List.any_eq_true] at hc
        obtain ⟨z, hz, hzc⟩ := hc
        rcases List.mem_append.mp hz with hpre | hs
        · rcases List.mem_append.mp hpre with hp | hmid
          · exact .inr ⟨B, hB, List.any_eq_true.mpr ⟨z, hsub_old z (List.mem_append_left _ hp), hzc⟩⟩
          · rw [List.mem_singleton.mp hmid] at hzc
            by_cases hℓ : ℓ' = ℓ_s
            · exact hℓ ▸ hΩ_ls
            · have h1 := Val.containsLoan_false_of_isPlainVal hplain ℓ'
              simp only [Val.containsLoanShr, beq_false_of_ne hℓ, Bool.false_or] at hzc
              rw [Val.containsLoan_of_containsLoanShr hzc] at h1; cases h1
        · exact .inr ⟨B, hB, List.any_eq_true.mpr ⟨z, hsub_old z (List.mem_append_right _ hs), hzc⟩⟩
      · simp only [Bool.eq_false_iff.mpr he, Bool.false_eq_true, ↓reduceIte] at hc
        exact .inr ⟨B, hB, hc⟩
  have henv_not_ℓs : ∀ id' u', Ω'.get? id' = some u' → u'.containsLoanShr ℓ_s = Bool.false := by
    intro id' u' hg
    cases hc : u'.containsLoanShr ℓ_s with
    | false => rfl
    | true =>
      exfalso
      have hpos_env : 1 ≤ u'.countLoanShr ℓ_s := Val.containsLoanShr_iff_countLoanShr_pos.mp hc
      have hA'_mem : ({ A with vals := vals' } : RegionAbs) ∈ Ω'.abs :=
        List.mem_map.mpr ⟨A, hmemA, by simp⟩
      have h_in_vals' : Val.loanShr ℓ_s v_plain ∈ vals' :=
        List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self)
      have hpos_abs : 1 ≤ absSumCnt (Val.countLoanShr ℓ_s) Ω'.abs := by
        have hle1 : 1 ≤ (Val.loanShr ℓ_s v_plain).countLoanShr ℓ_s := by simp [Val.countLoanShr]
        have hle_sum : ∀ {x : Nat} {xs : List Nat}, x ∈ xs → x ≤ xs.sum := fun {x xs} hx => by
          induction xs with
          | nil => cases hx
          | cons a tl ih =>
            rcases List.mem_cons.mp hx with rfl | htl
            · simp
            · have := ih htl; simp only [List.sum_cons]; omega
        exact Nat.le_trans hle1 (Nat.le_trans
          (hle_sum (List.mem_map_of_mem (f := Val.countLoanShr ℓ_s) h_in_vals'))
          (hle_sum (List.mem_map_of_mem (f := fun B => listSumCnt (Val.countLoanShr ℓ_s) B.vals) hA'_mem)))
      exact (hwf'.uniqueLoanShr ℓ_s).2.2.2 ⟨⟨id', u', hg, by omega⟩, by omega⟩
  have hExt' : ExtSymCtxPin S_sym_ext S_sym Ω' := by
    intro σ sr hs
    obtain ⟨⟨B, hB, τ_p, R_p, hp⟩, hnl, hnv, hss⟩ := hExt σ sr hs
    refine ⟨⟨if B.absId == A.absId then { B with vals := vals' } else B, List.mem_map_of_mem hB,
        τ_p, R_p, by split <;> exact hp⟩,
      fun C' hC' p hp' => by
        obtain ⟨C, hC, rfl⟩ := List.mem_map.mp hC'
        exact hnl C hC p (by split at hp' <;> exact hp'),
      fun hc => hnv ?_, hss⟩
    rcases hc with ⟨id', w', hg', hwc⟩ | ⟨C', hC', hcs⟩
    · rcases EnvStateITree.containsValsSym_of_update hupd (.inl ⟨id', w', hg', hwc⟩) with hbot | hΩc
      · cases hbot
      · exact hΩc
    · obtain ⟨C, hC, rfl⟩ := List.mem_map.mp hC'
      by_cases he : (C.absId == A.absId) = Bool.true
      · have hCA := State.eq_of_findAbs?_of_uniqueAbsAt hA₀ huniq₀ hC he; subst hCA
        simp only [he, ↓reduceIte, RegionAbs.containsValsSym, List.any_eq_true] at hcs
        obtain ⟨v, hv, hvc⟩ := hcs
        rcases List.mem_append.mp hv with hpre | hs_v
        · rcases List.mem_append.mp hpre with hp_v | hmid
          · exact .inr ⟨C, hC, List.any_eq_true.mpr ⟨v, hsub_old v (List.mem_append_left _ hp_v), hvc⟩⟩
          · rw [List.mem_singleton.mp hmid] at hvc
            exact EnvStateITree.containsValsSym_of_lookup hlook (by simpa [Val.containsSym] using hvc)
        · exact .inr ⟨C, hC, List.any_eq_true.mpr ⟨v, hsub_old v (List.mem_append_right _ hs_v), hvc⟩⟩
      · simp only [Bool.eq_false_iff.mpr he, Bool.false_eq_true, ↓reduceIte] at hcs
        exact .inr ⟨C, hC, hcs⟩
  have hedges' : HandoffEdgesWF Ω' edges := fun e he => by
    obtain ⟨⟨P, hP, hPid⟩, ⟨C, hC, hCid, hmem_w⟩⟩ := hedges e he
    refine ⟨⟨_, List.mem_map_of_mem hP, by split <;> exact hPid⟩,
      ⟨_, List.mem_map_of_mem hC, by split <;> exact hCid, by split <;> exact hmem_w⟩⟩
  have hdag' : ∀ P ∈ Ω'.abs,
      (ctx.consumers P.absId).Nodup ∧
      (∀ cid, cid ∈ ctx.consumers P.absId ↔ ∃ C ∈ Ω'.abs, C.absId = cid ∧ P.absId ∈ C.waitsOn) ∧
      (∀ cid, ctx.edgeChildTys P.absId cid = P.edgeOutTysFor cid) ∧
      ctx.consumers P.absId = P.consumers := by
    intro P hP
    obtain ⟨P₀, hP₀, rfl⟩ := List.mem_map.mp hP
    have hmeta : ∀ B : RegionAbs,
        (if B.absId == A.absId then { B with vals := vals' } else B).absId = B.absId ∧
        (if B.absId == A.absId then { B with vals := vals' } else B).waitsOn = B.waitsOn ∧
        (if B.absId == A.absId then { B with vals := vals' } else B).edgeOutTysFor = B.edgeOutTysFor ∧
        (if B.absId == A.absId then { B with vals := vals' } else B).consumers = B.consumers :=
      fun B => by split <;> exact ⟨rfl, rfl, rfl, rfl⟩
    obtain ⟨hp1, hp2, hp3, hp4⟩ := hdag P₀ hP₀
    obtain ⟨hi, _, he, hc⟩ := hmeta P₀
    rw [hi, he, hc]
    refine ⟨hp1, fun cid => (hp2 cid).trans ⟨fun ⟨C₀, hC₀, hcid, hw⟩ => ?_, fun ⟨C, hC, hcid, hw⟩ => ?_⟩, hp3, hp4⟩
    · exact ⟨_, List.mem_map_of_mem hC₀, (hmeta C₀).1.trans hcid, (hmeta C₀).2.1.symm ▸ hw⟩
    · obtain ⟨C₀, hC₀, rfl⟩ := List.mem_map.mp hC
      exact ⟨C₀, hC₀, (hmeta C₀).1 ▸ hcid, (hmeta C₀).2.1 ▸ hw⟩
  iapply LLBC.Iris.LUpd_intro
  isplitl []; · ipureintro; exact hwf'
  unfold OwnStateNestedBaseFrameAt OwnStateNested
  iexists L, S, S_sym, uMap, fracsEnv, loanFracsEnv', fracsReq, fracsOut, f_pool, ls_pool
  isplitl []; · ipureintro; exact hExt'
  iexists edges
  isplitl []
  · ipureintro
    refine ⟨⟨hwf'.wf.allUniqueAbs,
      hsb_perm.nodup_iff.mpr hsb_nd,
      fun σ hm => hsb_dom σ (hsb_perm.subset hm),
      fun B' hB' p hp hnp => by
        obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hB'
        exact hproj_dom B hB p (by split at hp <;> exact hp) hnp,
      hls, hcov,
      fun ℓ' hc' => hpool_res ℓ' (hcls_back ℓ' hc'),
      fun ℓ' ⟨id', u', hg, hcs⟩ => by
        have hne : ℓ' ≠ ℓ_s := fun he => by subst he; rw [henv_not_ℓs id' u' hg] at hcs; cases hcs
        rw [hfold_e, hfold_a, hfold_l_ne ℓ' hne]
        change (Ω.set id v_root').get? id' = some u' at hg
        by_cases hid' : id' = id
        · subst hid'; rw [State.set_self] at hg; cases hg
          rcases containsLoanShr_of_val_update hvu hcs with h0 | hbot
          · exact hshr_e ℓ' ⟨id', v_root, hget, h0⟩
          · cases hbot
        · rw [State.set_ne _ _ hid'] at hg; exact hshr_e ℓ' ⟨id', u', hg, hcs⟩,
      fun ℓ' B' hB' hc => by
        rw [hfold_e, hfold_a]
        obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hB'
        by_cases he : (B.absId == A.absId) = Bool.true
        · have hBA := State.eq_of_findAbs?_of_uniqueAbsAt hA₀ huniq₀ hB he; subst hBA
          simp only [he, ↓reduceIte]; rw [hq_req_A ℓ']; trivial
        · simp only [Bool.eq_false_iff.mpr he, Bool.false_eq_true, ↓reduceIte] at hc ⊢
          exact hshr_a ℓ' B hB hc,
      fun ℓ' q' hq => by
        obtain ⟨hbor_q, hno_q, hft_q⟩ := hqt ℓ' q' hq
        refine ⟨?_, fun hc' => hno_q (hcls_back ℓ' hc'), by rw [hfold_e, hfold_a]; exact hft_q⟩
        rcases hbor_q with ⟨id', u', hg, hc⟩ | ⟨B, hB, hc⟩
        · by_cases hid' : id' = id
          · subst hid'; rw [hget] at hg; cases hg
            exact .inl ⟨id', v_root', State.set_self ..,
              containsBorrowShrRes_of_val_lookup_update_false_static hvl hvu (h_nb_u ℓ') hc⟩
          · exact .inl ⟨id', u', by show (Ω.set id v_root').get? id' = some u'; rwa [State.set_ne _ _ hid'], hc⟩
        · refine .inr ⟨_, List.mem_map_of_mem hB, ?_⟩
          by_cases he : (B.absId == A.absId) = Bool.true
          · have hBA := State.eq_of_findAbs?_of_uniqueAbsAt hA₀ huniq₀ hB he; subst hBA
            simp only [he, ↓reduceIte, RegionAbs.containsBorrowShrRes, List.any_eq_true] at hc ⊢
            obtain ⟨z, hz, hzc⟩ := hc
            rw [hvals] at hz; rcases List.mem_append.mp hz with hpre | hs
            · rcases List.mem_append.mp hpre with hp | hmid
              · exact ⟨z, List.mem_append_left _ (List.mem_append_left _ hp), hzc⟩
              · rw [List.mem_singleton.mp hmid] at hzc; cases hzc
            · exact ⟨z, List.mem_append_right _ hs, hzc⟩
          · simp [Bool.eq_false_iff.mpr he, hc],
      fun ℓ' hs => by rw [hfold_e, hfold_a] at hs; exact hS ℓ' hs,
      fun ℓ' v_shr hf' => by rw [hfind ℓ'] at hf'; exact hval ℓ' v_shr hf',
      hagree.congr_state (fun ℓ' _ _ => hfind ℓ') (fun ℓ' _ => hfind ℓ'),
      fun ℓ' ℓ_pl hLe => by
        obtain ⟨hcl, hnls, hnlm, hLℓ⟩ := hL_ext ℓ' ℓ_pl hLe
        have hne_leak : ℓ' ≠ ℓ_leak := fun he => hnlm (he ▸ hΩ_lm)
        have hne_s : ℓ' ≠ ℓ_s := fun he => hnls (he ▸ hΩ_ls)
        have hno_cl_u : (Val.borrowMut ℓ_leak (.loanShr ℓ_s v_plain)).containsLoan ℓ' = Bool.false := by
          simp [Val.containsLoan, beq_false_of_ne hne_leak, beq_false_of_ne hne_s,
            Val.containsLoan_false_of_isPlainVal hplain ℓ']
        refine ⟨?_, fun hc' => hnls (hcls_back ℓ' hc'), fun hcm' => hnlm ?_, hLℓ⟩
        · rcases hcl with ⟨id', u', hg, hc⟩ | ⟨B, hB, hc⟩
          · by_cases hid' : id' = id
            · subst hid'; rw [hget] at hg; cases hg
              exact .inl ⟨id', v_root', State.set_self ..,
                containsLoan_of_val_lookup_update_false_static hvl hvu hno_cl_u hc⟩
            · exact .inl ⟨id', u', by show (Ω.set id v_root').get? id' = some u'; rwa [State.set_ne _ _ hid'], hc⟩
          · refine .inr ⟨_, List.mem_map_of_mem hB, ?_⟩
            by_cases he : (B.absId == A.absId) = Bool.true
            · have hBA := State.eq_of_findAbs?_of_uniqueAbsAt hA₀ huniq₀ hB he; subst hBA
              simp only [he, ↓reduceIte, RegionAbs.containsLoan, RegionAbs.containsValsLoan,
                Bool.or_eq_true, List.any_eq_true] at hc ⊢
              rcases hc with ⟨z, hz, hzc⟩ | hp
              · rw [hvals] at hz; rcases List.mem_append.mp hz with hpre | hs
                · rcases List.mem_append.mp hpre with hp₀ | hmid
                  · exact .inl ⟨z, List.mem_append_left _ (List.mem_append_left _ hp₀), hzc⟩
                  · rw [List.mem_singleton.mp hmid] at hzc
                    simp [Val.containsLoan, beq_false_of_ne hne_leak] at hzc
                · exact .inl ⟨z, List.mem_append_right _ hs, hzc⟩
              · exact .inr hp
            · simp [Bool.eq_false_iff.mpr he, hc]
        · rcases hcm' with ⟨id', u', hg, hcm⟩ | ⟨B', hB', hcm⟩
          · change (Ω.set id v_root').get? id' = some u' at hg
            by_cases hid' : id' = id
            · subst hid'; rw [State.set_self] at hg; cases hg
              exact .inl ⟨id', v_root, hget, containsLoanMut_of_update_bot_static hvu hcm⟩
            · rw [State.set_ne _ _ hid'] at hg; exact .inl ⟨id', u', hg, hcm⟩
          · obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hB'
            by_cases he : (B.absId == A.absId) = Bool.true
            · have hBA := State.eq_of_findAbs?_of_uniqueAbsAt hA₀ huniq₀ hB he; subst hBA
              simp only [he, ↓reduceIte, RegionAbs.containsLoanMut, List.any_eq_true] at hcm
              obtain ⟨z, hz, hzc⟩ := hcm
              rcases List.mem_append.mp hz with hpre | hs
              · rcases List.mem_append.mp hpre with hp | hmid
                · exact .inr ⟨B, hB, List.any_eq_true.mpr ⟨z, hsub_old z (List.mem_append_left _ hp), hzc⟩⟩
                · rw [List.mem_singleton.mp hmid] at hzc
                  dsimp only [Val.containsLoanMut] at hzc
                  have h1 := Val.containsLoan_false_of_isPlainVal hplain ℓ'
                  rw [Val.containsLoan_of_containsLoanMut hzc] at h1; cases h1
              · exact .inr ⟨B, hB, List.any_eq_true.mpr ⟨z, hsub_old z (List.mem_append_right _ hs), hzc⟩⟩
            · simp only [Bool.eq_false_iff.mpr he, Bool.false_eq_true, ↓reduceIte] at hcm
              exact .inr ⟨B, hB, hcm⟩,
      hS_ext, hdag'⟩, hedges'⟩
  dsimp only [Ω', State.updateAbsVals, State.set]; iframe Henv' Habs' Hpool Hsb'

/-! ## Section 4: `ReorgITreeM.clearStaticAbs` -/

theorem NestedReorgBaseWF.preserves_clearStaticAbs {Ω : State} {ρ : SemEnv Eff} {A : RegionAbs}
    (hwf : NestedReorgBaseWF Ω ρ)
    (hA : Ω.findAbs? A.absId = some A)
    (hstatic : A.isStatic = Bool.true)
    (hempty : A.vals = [] ∧ A.projs = [])
    (hwaits : A.waitsOn = [])
    (hnoWaiter : ∀ C ∈ Ω.abs, A.absId ∉ C.waitsOn)
    (huniq : Ω.UniqueAbsAt A.absId) :
    NestedReorgBaseWF (Ω.removeAbs A.absId) ρ := by
  let Ω' := Ω.removeAbs A.absId
  have hreorg : ReorgITreeM (E := Eff) (R := PUnit) .llbcSharp Ω Ω' (fun _ => .panic) (fun _ => .panic) :=
    .clearStaticAbs hA hstatic hempty hwaits hnoWaiter huniq
  have hbase := clearStaticAbs_preserves_baseWF (Ω := Ω) A.absId
  have hpwf' := PartialStateWF.of_baseWF_bundle hwf.wf hbase
  have hclean' := hbase.2.2.2.2.2.2.2.2.1 hwf.loanShrClean
  have hu' := hbase.2.2.2.2.2.2.2.2.2 hwf.uniqueLoanShr
  obtain ⟨hebl', hshr'⟩ := hreorg.preserves_borrowsHaveLoan hwf.uniqueLoanShr
    hwf.envBorrowsHaveLoan hwf.sharedLoansBorrowsHaveLoan
  have hsym' : StateSymWT Ω' ρ := fun σ τ' hc => by
    apply hwf.symWT σ τ'
    rcases hc with hE | ⟨B, hB, w, hw, hwc⟩
    · exact .inl hE
    · exact .inr ⟨B, (List.mem_filter.mp hB).1, w, hw, hwc⟩
  have hsb_sub : ∀ σ, σ ∈ stateValSymBs Ω' → σ ∈ stateValSymBs Ω := fun σ hm => by
    dsimp only [stateValSymBs, Ω', State.removeAbs] at hm
    rcases List.mem_append.mp hm with he | ha
    · exact List.mem_append_left _ he
    · obtain ⟨B, hB, hBm⟩ := List.mem_flatMap.mp ha
      exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨B, (List.mem_filter.mp hB).1, hBm⟩)
  have hsymB_sub : ∀ {σ τ'}, StateSymBType Ω' σ τ' → StateSymBType Ω σ τ' := by
    rintro σ τ' (hE | ⟨B, hB, w, hw, hwc⟩)
    · exact .inl hE
    · exact .inr ⟨B, (List.mem_filter.mp hB).1, w, hw, hwc⟩
  have hproj' : StateProjWF Ω' := {
    inSlotNodup := fun B hB => hwf.projWF.inSlotNodup B (List.mem_filter.mp hB).1
    outSlotNodup := fun B hB => hwf.projWF.outSlotNodup B (List.mem_filter.mp hB).1
    noProjBorrowsInValSymBs := fun B hB σ τ' R hp hm =>
      hwf.projWF.noProjBorrowsInValSymBs B (List.mem_filter.mp hB).1 σ τ' R hp (hsb_sub σ hm)
    projLoansEqUpToRegions := fun B hB σ τ' hst =>
      hwf.projWF.projLoansEqUpToRegions B (List.mem_filter.mp hB).1 σ τ' (hsymB_sub hst)
    projLoansRefRegionMatch := fun B hB σ τ' hst =>
      hwf.projWF.projLoansRefRegionMatch B (List.mem_filter.mp hB).1 σ τ' (hsymB_sub hst)
    noRefInRef := fun σ τ' hst => hwf.projWF.noRefInRef σ τ' (hsymB_sub hst)
    projLoanRegionsNodup := fun σ =>
      (sublist_flatMap_filter (fun B : RegionAbs => B.absId != A.absId)
        (fun B => (B.projs.filter fun p => p.isProjLoans && (p.symId == σ)).flatMap AbsProj.regions)
        Ω.abs).nodup (hwf.projWF.projLoanRegionsNodup σ)
  }
  exact ⟨hpwf', hu', hclean', hebl', hshr', hsym', hproj',
    hreorg.preserves_waitsOnWF hwf.waitsOnWF,
    clearStaticAbs_preserves_pendingProjWF hA hempty hnoWaiter huniq hwf.pendingProjWF,
    hreorg.preserves_pendingProjSlotWF hwf.wf.uniqueLoanMut hwf.pendingProjSlotWF,
    fun B hB w hw => hwf.absNoNestedRef B (List.mem_filter.mp hB).1 w hw,
    hreorg.preserves_staticRegionsWFExt hwf.staticRegionsWF⟩

theorem reorg_clearStaticAbs_nested_sound {γt : LLBC.ThreadId} {M : CoPset}
    {bMap : Var → Option PL.BlockId} {qTargets : FracMap}
    {L_ext : Loan → Option LLBC.Loan} {S_ext : ShrCtx} {S_sym_ext : SymCtx} {ctx : NestedResCtx GF}
    {Ω : State} {ρ : SemEnv Eff} {A : RegionAbs}
    (hwf : NestedReorgBaseWF Ω ρ)
    (hA : Ω.findAbs? A.absId = some A)
    (hstatic : A.isStatic = Bool.true)
    (hempty : A.vals = [] ∧ A.projs = [])
    (hwaits : A.waitsOn = [])
    (hnoWaiter : ∀ C ∈ Ω.abs, A.absId ∉ C.waitsOn)
    (huniq : Ω.UniqueAbsAt A.absId) :
    ⊢ OwnStateNestedBaseFrameAt (GF := GF) γt M bMap qTargets L_ext S_ext ctx Ω ρ S_sym_ext -∗
      LLBC.Iris.LUpd γt M
        iprop(⌜NestedReorgBaseWF (Ω.removeAbs A.absId) ρ⌝ ∗
          OwnStateNestedBaseFrameAt γt M bMap qTargets L_ext S_ext ctx (Ω.removeAbs A.absId) ρ S_sym_ext) := by
  let Ω' := Ω.removeAbs A.absId
  have hwf' := hwf.preserves_clearStaticAbs hA hstatic hempty hwaits hnoWaiter huniq
  have hmemA : A ∈ Ω.abs := List.mem_of_find?_eq_some hA
  have hfind : ∀ ℓ', Ω'.findSharedLoanVal? ℓ' = Ω.findSharedLoanVal? ℓ' :=
    clearStaticAbs_findSharedLoanVal? hwf.wf.allUniqueAbs hwf.uniqueLoanShr hA hempty
  iintro Hframe
  icases OwnStateNestedBaseFrameAt.destr $$ Hframe with
    ⟨%L, %S, %S_sym, %uMap, %fracsEnv, %loanFracsEnv, %fracsReq, %fracsOut,
      %f_pool, %ls_pool, %edges, %hExt, ⟨%hpure, %hedges⟩, Henv, Habs, Hpool, Hsb⟩
  rcases hpure with ⟨hnd, hsb_nd, hsb_dom, hproj_dom, hls, hcov, hpool_res, hshr_e, hshr_a,
    hqt, hS, hval, hagree, hL_ext, hS_ext, hdag⟩
  icases (OwnAbsListNested.focus_abs hnd hmemA).mp $$ Habs with ⟨HA, Habs_rem⟩
  ihave %hf_out_A : ⌜fracsOut A.absId = FracMap.empty⌝ $$ [HA]
  · irevert HA; dsimp only [OwnAbsEntryNested]
    rw [hstatic]; simp only [↓reduceIte]
    iintro ⟨_, %_, _, _, %hf, _⟩
    ipureintro; exact funext hf
  have hfold_a : foldAbsFrac Ω'.abs fracsOut = foldAbsFrac Ω.abs fracsOut := by
    have hrem := foldAbsFrac_removeAbs fracsOut hmemA hnd
    dsimp only [Ω', State.removeAbs]
    rw [hrem, hf_out_A, FracMap.empty_add]
  have hsb_perm : (stateValSymBs Ω').Perm (stateValSymBs Ω) := by
    dsimp only [stateValSymBs, Ω', State.removeAbs]
    have h2 := absValSymBs_removeAbs hmemA hnd
    rw [hempty.1, List.flatMap_nil, List.nil_append] at h2
    exact List.Perm.append_left _ h2.symm
  ihave Hsb' : symRawShrBagOf (GF := GF) γt S_sym (stateValSymBs Ω') $$ [Hsb]
  · iapply (symRawShrBagOf_perm hsb_perm.symm) $$ Hsb
  have hExt' : ExtSymCtxPin S_sym_ext S_sym Ω' := by
    intro σ sr hs
    obtain ⟨⟨B, hB, τ_p, R_p, hp⟩, hnl, hnv, hss⟩ := hExt σ sr hs
    have hBA_ne : B.absId ≠ A.absId := fun he => by
      have hBA := abs_eq_of_nodup_absId hnd hB hmemA he
      subst hBA; rw [hempty.2] at hp; cases hp
    refine ⟨⟨B, List.mem_filter.mpr ⟨hB, bne_iff_ne.mpr hBA_ne⟩, τ_p, R_p, hp⟩,
      fun C hC => hnl C (List.mem_filter.mp hC).1,
      fun hc => hnv ?_, hss⟩
    rcases hc with hE | ⟨C, hC, hcs⟩
    · exact .inl hE
    · exact .inr ⟨C, (List.mem_filter.mp hC).1, hcs⟩
  have hedges' : HandoffEdgesWF Ω' edges := fun e he => by
    obtain ⟨⟨P, hP, hPid⟩, ⟨C, hC, hCid, hmem_w⟩⟩ := hedges e he
    have hP_ne : P.absId ≠ A.absId := fun heq => hnoWaiter C hC (heq ▸ hPid ▸ hmem_w)
    have hC_ne : C.absId ≠ A.absId := fun heq => by
      have hCA := abs_eq_of_nodup_absId hnd hC hmemA heq
      subst hCA; rw [hwaits] at hmem_w; cases hmem_w
    exact ⟨⟨P, List.mem_filter.mpr ⟨hP, bne_iff_ne.mpr hP_ne⟩, hPid⟩,
      ⟨C, List.mem_filter.mpr ⟨hC, bne_iff_ne.mpr hC_ne⟩, hCid, hmem_w⟩⟩
  have hcls_back : ∀ ℓ', Ω'.containsLoanShr ℓ' → Ω.containsLoanShr ℓ' := by
    rintro ℓ' (hE | ⟨B, hB, hc⟩)
    · exact .inl hE
    · exact .inr ⟨B, (List.mem_filter.mp hB).1, hc⟩
  iapply LLBC.Iris.LUpd_intro
  isplitl []; · ipureintro; exact hwf'
  unfold OwnStateNestedBaseFrameAt OwnStateNested
  iexists L, S, S_sym, uMap, fracsEnv, loanFracsEnv, fracsReq, fracsOut, f_pool, ls_pool
  isplitl []; · ipureintro; exact hExt'
  iexists edges
  isplitl []
  · ipureintro
    refine ⟨⟨hwf'.wf.allUniqueAbs,
      hsb_perm.nodup_iff.mpr hsb_nd,
      fun σ hm => hsb_dom σ (hsb_perm.subset hm),
      fun B hB => hproj_dom B (List.mem_filter.mp hB).1,
      hls, hcov,
      fun ℓ' hc' => hpool_res ℓ' (hcls_back ℓ' hc'),
      fun ℓ' hex => by rw [show Ω'.env = Ω.env from rfl, hfold_a]; exact hshr_e ℓ' hex,
      fun ℓ' B hB hc => by rw [hfold_a]; exact hshr_a ℓ' B (List.mem_filter.mp hB).1 hc,
      fun ℓ' q' hq => by
        obtain ⟨hbor_q, hno_q, hft_q⟩ := hqt ℓ' q' hq
        refine ⟨?_, fun hc' => hno_q (hcls_back ℓ' hc'), by rw [hfold_a]; exact hft_q⟩
        rcases hbor_q with hE | ⟨B, hB, hc⟩
        · exact .inl hE
        · have hBA_ne : B.absId ≠ A.absId := fun he => by
            have hBA := abs_eq_of_nodup_absId hnd hB hmemA he
            subst hBA; simp [RegionAbs.containsBorrowShrRes, hempty.1] at hc
          exact .inr ⟨B, List.mem_filter.mpr ⟨hB, bne_iff_ne.mpr hBA_ne⟩, hc⟩,
      fun ℓ' hs => by rw [hfold_a] at hs; exact hS ℓ' hs,
      fun ℓ' v_shr hf' => by rw [hfind ℓ'] at hf'; exact hval ℓ' v_shr hf',
      hagree.congr_state (fun ℓ' _ _ => hfind ℓ') (fun ℓ' _ => hfind ℓ'),
      fun ℓ' ℓ_pl hLe => by
        obtain ⟨hcl, hnls, hnlm, hLℓ⟩ := hL_ext ℓ' ℓ_pl hLe
        refine ⟨?_, fun hc' => hnls (hcls_back ℓ' hc'),
          fun hcm' => hnlm (hcm'.imp id fun ⟨B, hB, hc⟩ => ⟨B, (List.mem_filter.mp hB).1, hc⟩),
          hLℓ⟩
        rcases hcl with hE | ⟨B, hB, hc⟩
        · exact .inl hE
        · have hBA_ne : B.absId ≠ A.absId := fun he => by
            have hBA := abs_eq_of_nodup_absId hnd hB hmemA he
            subst hBA
            simp [RegionAbs.containsLoan, RegionAbs.containsValsLoan, RegionAbs.containsProjsLoan,
              hempty.1, hempty.2] at hc
          exact .inr ⟨B, List.mem_filter.mpr ⟨hB, bne_iff_ne.mpr hBA_ne⟩, hc⟩,
      hS_ext,
      fun P hP => by
        obtain ⟨hp1, hp2, hp3, hp4⟩ := hdag P (List.mem_filter.mp hP).1
        refine ⟨hp1, fun cid => (hp2 cid).trans ⟨fun ⟨C, hC, hcid, hw⟩ => ?_,
          fun ⟨C, hC, hcid, hw⟩ => ⟨C, (List.mem_filter.mp hC).1, hcid, hw⟩⟩, hp3, hp4⟩
        have hCA_ne : C.absId ≠ A.absId := fun he => by
          have hCA := abs_eq_of_nodup_absId hnd hC hmemA he
          subst hCA; rw [hwaits] at hw; cases hw
        exact ⟨C, List.mem_filter.mpr ⟨hC, bne_iff_ne.mpr hCA_ne⟩, hcid, hw⟩⟩, hedges'⟩
  dsimp only [Ω', State.removeAbs]; iframe Henv Habs_rem Hpool Hsb'

end ReorgStaticHelpers

end LeanDev.LLBCSharp.IrisWP
