import LeanDev.LLBCSharp.IrisWP.StateRelSoundJoinNested

/-!
# Stage 1b `joinNestedMutBor` State-Level Soundness (`StateRelSoundJoinMutBor`)

Companion module to `StateRelSoundJoinNested` proving state-level soundness over
`OwnStateNested` for `StateRelITree.joinNestedMutBor` (`synthesizeJoinNestedMutBorITree`
under `v₀.canMove = Bool.true`):
1. Minimal `toSymbolicWithBorrows` / `ProjResShr` / `ProjResMut` / `collectHelperOutTable`
   and hole-update helper lemmas.
2. `OwnAbsEntryNested` constructors for `A_outer`, `A_pipe`, and `A_main` using `GhostMap`
   synchronization (`encodeShrList` / `ProjResShr_congr_shrListSnapEq`).
3. Main theorem `stateRel_joinNestedMutBor_sound`, returning
   `∃ L' S_sym' ctx' ρ' fracsEnv' fracsAbsReq' fracsAbsOut' f_pool'`.
-/

namespace LeanDev.LLBCSharp.IrisWP

open _root_.Iris _root_.Iris.Std _root_.Iris.Algebra _root_.Iris.BI
open _root_.Iris.ProofMode
open LeanDev.LLBC.Iris

section JoinMutBorHelpers

variable {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
  {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]

/-! ## Section 1: Pure, Symbolic-Projection, and Hole-Update Helpers -/

private theorem eqUpToRegions_trans {τ₁ τ₂ τ₃ : Ty}
    (h₁ : EqUpToRegions τ₁ τ₂) (h₂ : EqUpToRegions τ₂ τ₃) : EqUpToRegions τ₁ τ₃ :=
  eqUpToRegions_iff_eraseRegions_eq.mpr
    ((eqUpToRegions_iff_eraseRegions_eq.mp h₁).trans (eqUpToRegions_iff_eraseRegions_eq.mp h₂))

private theorem eqUpToRegions_symm {τ₁ τ₂ : Ty}
    (h : EqUpToRegions τ₁ τ₂) : EqUpToRegions τ₂ τ₁ :=
  eqUpToRegions_iff_eraseRegions_eq.mpr (eqUpToRegions_iff_eraseRegions_eq.mp h).symm

private theorem isPlainVal_noRefs {v : Val} (h : v.isPlainVal = Bool.true) :
    (∀ ℓ, v.containsBorrowShrRes ℓ = Bool.false) ∧
    (∀ ℓ, v.containsLoanShr ℓ = Bool.false) ∧
    (∀ ℓ, v.containsLoanMut ℓ = Bool.false) ∧
    activeLoanMutTys v = [] ∧ activeBorrowMutTys v = [] ∧ v.activeBorrowsMutData = [] := by
  induction v <;> simp_all [Val.isPlainVal, Val.containsBorrowShrRes, Val.containsLoanShr,
    Val.containsLoanMut, activeLoanMutTys, activeBorrowMutTys, Val.activeBorrowsMutData]

private theorem toAbs_isPlainVal_props {v : Val} {As : List RegionAbs}
    (hto : ToAbs v As) (hp : v.isPlainVal = Bool.true) :
    As.flatMap RegionAbs.projs = [] ∧
    (∀ A ∈ As, ∀ w ∈ A.vals, w.isPlainVal = Bool.true) := by
  induction hto with
  | empty _ => exact ⟨rfl, fun _ h => nomatch h⟩
  | plain _ _ _ => exact ⟨rfl, fun A hA w hw => by
      rcases List.mem_singleton.mp hA with rfl
      rcases List.mem_singleton.mp hw with rfl; exact hp⟩
  | sumLeft _ ih | sumRight _ ih => exact ih hp
  | pair _ _ _ ihl ihr =>
    simp only [Val.isPlainVal, Bool.and_eq_true] at hp
    obtain ⟨pl, vl⟩ := ihl hp.1; obtain ⟨pr, vr⟩ := ihr hp.2
    refine ⟨by simp [List.flatMap_append, pl, pr], fun A hA w hw => ?_⟩
    rcases List.mem_append.mp hA with hl | hr
    · exact vl A hl w hw
    · exact vr A hr w hw
  | sharedBorrow _ _ _ _ | sharedLoan _ _ _ _ | mutLoan _ _ _ _
  | mutBorrow _ _ _ _ _ _ _ | symB _ _ _ _ _ _ =>
    simp [Val.isPlainVal] at hp

private theorem toAbs_of_canMove_hasNoSymB_props {v : Val} {As : List RegionAbs}
    (hto : ToAbs v As) (hm : v.canMove = Bool.true) (hn : v.hasNoSymB = Bool.true) (hmp : v.mutBorrowPayloadsPlain = Bool.true) :
    As.flatMap RegionAbs.projs = [] ∧
    (∀ ℓ, (As.flatMap RegionAbs.vals).any (Val.containsBorrowShrRes ℓ) = v.containsBorrowShrRes ℓ) ∧
    (∀ ℓ, (As.flatMap RegionAbs.vals).any (Val.containsLoanShr ℓ) = Bool.false) ∧
    (∀ ℓ, (As.flatMap RegionAbs.vals).any (Val.containsLoanMut ℓ) = Bool.false) ∧
    (As.flatMap RegionAbs.vals).flatMap activeLoanMutTys = [] ∧
    (As.flatMap RegionAbs.vals).flatMap activeBorrowMutTys = activeBorrowMutTys v ∧
    (As.flatMap RegionAbs.vals).flatMap Val.activeBorrowsMutData = v.activeBorrowsMutData := by
  have hnoBor_props : ∀ w : Val, w.hasNoLoansOrBorrows = Bool.true →
      (∀ ℓ, w.containsBorrowShrRes ℓ = Bool.false) ∧ activeBorrowMutTys w = [] ∧ w.activeBorrowsMutData = [] := by
    intro w hno; induction w with
    | lit _ | rawPtr _ _ _ | bot _ | sym _ _ | symB _ _ | ignored _ => exact ⟨fun _ => rfl, rfl, rfl⟩
    | left _ _ ih | right _ _ ih => exact ih hno
    | pair _ _ ih₀ ih₁ =>
      simp only [Val.hasNoLoansOrBorrows, Bool.and_eq_true] at hno
      obtain ⟨a1, a2, a3⟩ := ih₀ hno.1; obtain ⟨b1, b2, b3⟩ := ih₁ hno.2
      exact ⟨fun ℓ => by simp [Val.containsBorrowShrRes, a1 ℓ, b1 ℓ], by simp [activeBorrowMutTys, a2, b2], by simp [Val.activeBorrowsMutData, a3, b3]⟩
    | loanMut _ _ | borrowMut _ _ | loanShr _ _ | borrowShr _ _ | borrowRes _ _ => simp [Val.hasNoLoansOrBorrows] at hno
  induction hto with
  | @empty v' hno => obtain ⟨hbr, hbm, hbmd⟩ := hnoBor_props v' hno; exact ⟨rfl, fun ℓ => by simp [hbr ℓ], fun _ => rfl, fun _ => rfl, rfl, hbm.symm, hbmd.symm⟩
  | plain _ _ hp =>
    obtain ⟨hbr, hls, hlm, hal, hab, hbd⟩ := isPlainVal_noRefs hp
    exact ⟨rfl, fun ℓ => by simp [hbr ℓ], fun ℓ => by simp [hls ℓ], fun ℓ => by simp [hlm ℓ], by simp [hal], by simp [hab], by simp [hbd]⟩
  | sumLeft _ ih | sumRight _ ih => exact ih hm hn hmp
  | pair _ _ _ ihl ihr =>
    simp only [Val.canMove, Val.canTakeMutBor, Val.hasNoSymB, Val.mutBorrowPayloadsPlain, Bool.and_eq_true] at hm hn hmp
    rcases ihl hm.1 hn.1 hmp.1 with ⟨a1, a2, a3, a4, a6, a7, a8⟩; rcases ihr hm.2 hn.2 hmp.2 with ⟨b1, b2, b3, b4, b6, b7, b8⟩
    refine ⟨by simp [List.flatMap_append, a1, b1],
      fun ℓ => by simp [List.flatMap_append, List.any_append, a2 ℓ, b2 ℓ, Val.containsBorrowShrRes],
      fun ℓ => by simp [List.flatMap_append, List.any_append, a3 ℓ, b3 ℓ], fun ℓ => by simp [List.flatMap_append, List.any_append, a4 ℓ, b4 ℓ],
      by simp [List.flatMap_append, a6, b6], by simp [List.flatMap_append, a7, b7, activeBorrowMutTys],
      by simp [List.flatMap_append, a8, b8, Val.activeBorrowsMutData]⟩
  | sharedBorrow _ _ _ _ => exact ⟨rfl, fun _ => by simp [Val.containsBorrowShrRes], fun _ => rfl, fun _ => rfl, rfl, rfl, rfl⟩
  | sharedLoan _ _ _ _ | mutLoan _ _ _ _ => simp [Val.canMove, Val.canTakeMutBor] at hm
  | symB _ _ _ _ _ _ => simp [Val.hasNoSymB] at hn
  | @mutBorrow ℓ w As_in _ _ _ _ hinner _ _ hty =>
    have hp_w : w.isPlainVal = Bool.true := hmp; obtain ⟨hp_in, hw_in⟩ := toAbs_isPlainVal_props hinner hp_w; have hw_props := isPlainVal_noRefs hp_w
    have hvals_p : ∀ z ∈ As_in.flatMap RegionAbs.vals, z.isPlainVal = Bool.true := fun z hz => by
      obtain ⟨B, hB, hzB⟩ := List.mem_flatMap.mp hz; exact hw_in B hB z hzB
    have hbr_in : ∀ ℓ', (As_in.flatMap RegionAbs.vals).any (Val.containsBorrowShrRes ℓ') = Bool.false := fun ℓ' =>
      List.any_eq_false.mpr fun z hz => by simp [(isPlainVal_noRefs (hvals_p z hz)).1 ℓ']
    have hls_in : ∀ ℓ', (As_in.flatMap RegionAbs.vals).any (Val.containsLoanShr ℓ') = Bool.false := fun ℓ' =>
      List.any_eq_false.mpr fun z hz => by simp [(isPlainVal_noRefs (hvals_p z hz)).2.1 ℓ']
    have hlm_in : ∀ ℓ', (As_in.flatMap RegionAbs.vals).any (Val.containsLoanMut ℓ') = Bool.false := fun ℓ' =>
      List.any_eq_false.mpr fun z hz => by simp [(isPlainVal_noRefs (hvals_p z hz)).2.2.1 ℓ']
    refine ⟨by simp [List.flatMap_cons, hp_in],
      fun ℓ' => by simp [List.flatMap_cons, hbr_in ℓ', hw_props.1 ℓ', Val.containsBorrowShrRes],
      fun ℓ' => by simp [List.flatMap_cons, hls_in ℓ', Val.containsLoanShr],
      fun ℓ' => by simp [List.flatMap_cons, hlm_in ℓ', Val.containsLoanMut],
      by simp [List.flatMap_cons, List.flatMap_eq_nil_iff.mpr (fun z hz => (isPlainVal_noRefs (hvals_p z hz)).2.2.2.1), activeLoanMutTys],
      by simp [List.flatMap_cons, List.flatMap_eq_nil_iff.mpr (fun z hz => (isPlainVal_noRefs (hvals_p z hz)).2.2.2.2.1), activeBorrowMutTys, Val.ty, hty],
      by simp [List.flatMap_cons, List.flatMap_eq_nil_iff.mpr (fun z hz => (isPlainVal_noRefs (hvals_p z hz)).2.2.2.2.2), Val.activeBorrowsMutData, Val.ty, hty]⟩

private theorem canMove_hasNoSymB_props : ∀ {v : Val},
    v.canMove = Bool.true → v.hasNoSymB = Bool.true →
    v.hasOuterLoan = Bool.false ∧ v.isBot = Bool.false ∧
    (∀ ℓ, v.containsLoanShr ℓ = Bool.false) ∧
    (∀ ℓ, v.containsLoanMut ℓ = Bool.false) ∧
    (∀ ℓ, v.findSharedLoan? ℓ = none) ∧
    valAllSymBs v = [] := by
  intro v hm hn
  induction v with
  | lit _ | rawPtr _ _ _ | borrowShr _ _ | sym _ _ =>
    exact ⟨rfl, rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, rfl⟩
  | bot _ | loanMut _ _ | loanShr _ _ | borrowRes _ _ | ignored _ =>
    simp [Val.canMove, Val.canTakeMutBor] at hm
  | symB _ _ => simp [Val.hasNoSymB] at hn
  | left w _ ih | right w _ ih =>
    rcases ih hm hn with ⟨h1, _, h3, h4, h6, h7⟩
    exact ⟨h1, rfl, h3, h4, h6, h7⟩
  | borrowMut _ w ih =>
    rcases ih hm hn with ⟨_, _, h3, h4, h6, h7⟩
    exact ⟨rfl, rfl, h3, h4, h6, h7⟩
  | pair v₀ v₁ ih₀ ih₁ =>
    simp only [Val.canMove, Val.canTakeMutBor, Bool.and_eq_true] at hm
    simp only [Val.hasNoSymB, Bool.and_eq_true] at hn
    rcases ih₀ hm.1 hn.1 with ⟨a1, _, a3, a4, a6, a7⟩
    rcases ih₁ hm.2 hn.2 with ⟨b1, _, b3, b4, b6, b7⟩
    exact ⟨by simp [Val.hasOuterLoan, a1, b1], rfl,
      fun ℓ => by simp [Val.containsLoanShr, a3 ℓ, b3 ℓ],
      fun ℓ => by simp [Val.containsLoanMut, a4 ℓ, b4 ℓ],
      fun ℓ => by simp [Val.findSharedLoan?, a6 ℓ, b6 ℓ],
      by simp [valAllSymBs, a7, b7]⟩

private def borrowMutLLBCMatch (L : Loan → LLBC.Loan) : Val → LLBC.Val → Prop
  | .pair v₀ v₁, .pair u₀ u₁ => borrowMutLLBCMatch L v₀ u₀ ∧ borrowMutLLBCMatch L v₁ u₁
  | .left v₀ _, .left u₀ _ | .right v₀ _, .right u₀ _ => borrowMutLLBCMatch L v₀ u₀
  | .borrowMut ℓ _, .borrowMut ℓ_pl _ => L ℓ = ℓ_pl
  | .lit _, _ | .rawPtr _ _ _, _ | .sym _ _, _ | .borrowShr _ _, _
  | .symB _ _, _ | .bot _, _ | .loanMut _ _, _ | .loanShr _ _, _
  | .borrowRes _ _, _ | .ignored _, _ => True
  | _, _ => False

private abbrev ShrOrigEntry := Loan × LLBC.Loan × PosFrac × LLBC.Val × DataVal

private def shrOfEntries (xs : List ShrOrigEntry) : ShrList :=
  xs.map fun (_, ℓ_pl, q, u_pl, _) => (ℓ_pl, q, u_pl)

private def fracOfEntries (xs : List ShrOrigEntry) : FracMap :=
  xs.foldr (fun (ℓ, _, q, _, _) acc => FracMap.add (FracMap.single ℓ q.toShrFrac) acc) FracMap.empty

private theorem shrOfEntries_append (xs ys : List ShrOrigEntry) :
    shrOfEntries (xs ++ ys) = shrOfEntries xs ++ shrOfEntries ys :=
  List.map_append ..

private theorem fracOfEntries_append (xs ys : List ShrOrigEntry) :
    fracOfEntries (xs ++ ys) = FracMap.add (fracOfEntries xs) (fracOfEntries ys) := by
  induction xs with
  | nil => simp [fracOfEntries, FracMap.empty_add]
  | cons x xs ih =>
    change FracMap.add (FracMap.single x.1 x.2.2.1.toShrFrac) (fracOfEntries (xs ++ ys)) =
      FracMap.add (FracMap.add (FracMap.single x.1 x.2.2.1.toShrFrac) (fracOfEntries xs)) (fracOfEntries ys)
    rw [ih, FracMap.add_assoc]

private theorem isPlainVal_hasNoBorrows {v : Val} (h : v.isPlainVal = Bool.true) : v.hasNoBorrows = Bool.true := by
  induction v <;> simp_all [Val.isPlainVal, Val.hasNoBorrows]

private theorem eqUpToRegions_sizeof_eq : ∀ {τ₁ τ₂ : Ty}, EqUpToRegions τ₁ τ₂ → τ₁.sizeof = τ₂.sizeof
  | .bool, .bool, _ | .int, .int, _ | .unit, .unit, _ | .rawPtr _, .rawPtr _, _
  | .ref _ _, .ref _ _, _ | .refMut _ _, .refMut _ _, _ => rfl
  | .pair _ _, .pair _ _, .pair h₀ h₁ | .sum _ _, .sum _ _, .sum h₀ h₁ => by simp [Ty.sizeof, eqUpToRegions_sizeof_eq h₀, eqUpToRegions_sizeof_eq h₁]
  | .unsafeCell _, .unsafeCell _, .unsafeCell h => by simp [Ty.sizeof, eqUpToRegions_sizeof_eq h]
  | .adt _, .adt _, .adt h => by cases h; simp [Ty.sizeof, LLBC.AdtSpec.sizeof]

private theorem llbc_eqUpToRegions_hasBorrows : ∀ t₁ t₂ : LLBC.Ty, LLBC.Ty.EqUpToRegions t₁ t₂ → t₁.hasBorrows = t₂.hasBorrows :=
  @LLBC.Ty.rec
    (motive_1 := fun l₁ => ∀ l₂, LLBC.TyList.EqUpToRegions l₁ l₂ → l₁.hasBorrows = l₂.hasBorrows)
    (motive_2 := fun s₁ => ∀ s₂, LLBC.AdtSpec.EqUpToRegions s₁ s₂ → s₁.hasBorrows = s₂.hasBorrows)
    (motive_3 := fun t₁ => ∀ t₂, LLBC.Ty.EqUpToRegions t₁ t₂ → t₁.hasBorrows = t₂.hasBorrows)
    (fun _ h => by cases h; rfl) (fun _ _ ih₀ ih₁ _ h => by cases h with | cons ha hb => simp [LLBC.TyList.hasBorrows, ih₀ _ ha, ih₁ _ hb])
    (fun _ _ _ _ _ rs _ iha _ hs => by cases hs with | @mk _ _ _ _ _ _ _ rs' _ hlen hargs =>
      simp only [LLBC.AdtSpec.hasBorrows_eq, LLBC.AdtSpec.regionArgs, LLBC.AdtSpec.typeArgs]; cases rs <;> cases rs' <;> simp at hlen ⊢ <;> exact iha _ hargs)
    (fun _ h => by cases h; rfl) (fun _ h => by cases h; rfl) (fun _ h => by cases h; rfl)
    (fun _ _ ih₀ ih₁ _ h => by cases h with | pair ha hb => simp [LLBC.Ty.hasBorrows, ih₀ _ ha, ih₁ _ hb])
    (fun _ _ ih₀ ih₁ _ h => by cases h with | sum ha hb => simp [LLBC.Ty.hasBorrows, ih₀ _ ha, ih₁ _ hb])
    (fun _ _ _ _ h => by cases h; rfl) (fun _ _ _ _ h => by cases h; rfl) (fun _ _ _ h => by cases h; rfl)
    (fun _ ih _ h => by cases h with | unsafeCell ha => simp [LLBC.Ty.hasBorrows, ih _ ha])
    (fun _ ih _ h => by cases h with | adt hs => exact ih _ hs)

private theorem eqUpToRegions_hasBorrows : ∀ {τ₁ τ₂ : Ty}, EqUpToRegions τ₁ τ₂ → τ₁.hasBorrows = τ₂.hasBorrows
  | .bool, .bool, _ | .int, .int, _ | .unit, .unit, _ | .rawPtr _, .rawPtr _, _ | .ref _ _, .ref _ _, _ | .refMut _ _, .refMut _ _, _ => rfl
  | .pair _ _, .pair _ _, .pair h₀ h₁ | .sum _ _, .sum _ _, .sum h₀ h₁ => by simp [Ty.hasBorrows, eqUpToRegions_hasBorrows h₀, eqUpToRegions_hasBorrows h₁]
  | .unsafeCell _, .unsafeCell _, .unsafeCell h => by simp [Ty.hasBorrows, eqUpToRegions_hasBorrows h]
  | .adt _, .adt _, .adt h => llbc_eqUpToRegions_hasBorrows (.adt _) (.adt _) (.adt h)

private theorem llbc_eq_of_eqUpToRegions_of_hasNoRegions :
    ∀ τ₁ : LLBC.Ty, llbcHasNoRegions τ₁ = Bool.true → ∀ τ₂ : LLBC.Ty, LLBC.Ty.EqUpToRegions τ₁ τ₂ → τ₁ = τ₂ :=
  @LLBC.Ty.rec
    (motive_1 := fun τs₁ => llbcListHasNoRegions τs₁ = Bool.true → ∀ τs₂ : LLBC.TyList, LLBC.TyList.EqUpToRegions τs₁ τs₂ → τs₁ = τs₂)
    (motive_2 := fun s₁ => llbcAdtHasNoRegions s₁ = Bool.true → ∀ s₂ : LLBC.AdtSpec, LLBC.AdtSpec.EqUpToRegions s₁ s₂ → s₁ = s₂)
    (motive_3 := fun τ₁ => llbcHasNoRegions τ₁ = Bool.true → ∀ τ₂ : LLBC.Ty, LLBC.Ty.EqUpToRegions τ₁ τ₂ → τ₁ = τ₂)
    (fun _ _ h => by cases h; rfl)
    (fun _ _ ih₀ ih₁ hem _ h => by cases h with | cons ha hb => simp only [llbcListHasNoRegions, Bool.and_eq_true] at hem; rw [ih₀ hem.1 _ ha, ih₁ hem.2 _ hb])
    (fun _ _ _ _ _ _ _ iha hem _ h => by cases h with | @mk _ _ _ _ _ _ _ rs' _ hlen hargs =>
      simp only [llbcAdtHasNoRegions, Bool.and_eq_true, List.isEmpty_iff] at hem; rcases hem with ⟨rfl, ha⟩
      have hrs₂ : rs' = [] := List.eq_nil_of_length_eq_zero hlen.symm; subst hrs₂; rw [iha ha _ hargs])
    (fun _ _ h => by cases h; rfl) (fun _ _ h => by cases h; rfl) (fun _ _ h => by cases h; rfl)
    (fun _ _ ih₀ ih₁ hem _ h => by cases h with | pair ha hb => simp only [llbcHasNoRegions, Bool.and_eq_true] at hem; rw [ih₀ hem.1 _ ha, ih₁ hem.2 _ hb])
    (fun _ _ ih₀ ih₁ hem _ h => by cases h with | sum ha hb => simp only [llbcHasNoRegions, Bool.and_eq_true] at hem; rw [ih₀ hem.1 _ ha, ih₁ hem.2 _ hb])
    (fun _ _ _ hem _ _ => by simp [llbcHasNoRegions] at hem) (fun _ _ _ hem _ _ => by simp [llbcHasNoRegions] at hem)
    (fun _ ih hem _ h => by cases h with | rawPtr ha => simp only [llbcHasNoRegions] at hem; rw [ih hem _ ha])
    (fun _ ih hem _ h => by cases h with | unsafeCell ha => simp only [llbcHasNoRegions] at hem; rw [ih hem _ ha])
    (fun _ ih hem _ h => by cases h with | adt ha => simp only [llbcHasNoRegions] at hem; rw [ih hem _ ha])

private theorem eq_of_eqUpToRegions_of_hasNoRegions : ∀ {τ₁ τ₂ : Ty}, τ₁.hasNoRegions = Bool.true → EqUpToRegions τ₁ τ₂ → τ₁ = τ₂
  | .bool, .bool, _, _ | .int, .int, _, _ | .unit, .unit, _, _ => rfl
  | .pair _ _, .pair _ _, hem, .pair h₀ h₁ | .sum _ _, .sum _ _, hem, .sum h₀ h₁ => by
    simp only [Ty.hasNoRegions, Bool.and_eq_true] at hem; rw [eq_of_eqUpToRegions_of_hasNoRegions hem.1 h₀, eq_of_eqUpToRegions_of_hasNoRegions hem.2 h₁]
  | .ref _ _, _, hem, _ | .refMut _ _, _, hem, _ => by simp [Ty.hasNoRegions] at hem
  | .rawPtr _, .rawPtr _, hem, .rawPtr h₀ | .unsafeCell _, .unsafeCell _, hem, .unsafeCell h₀ => by
    simp only [Ty.hasNoRegions] at hem; rw [eq_of_eqUpToRegions_of_hasNoRegions hem h₀]
  | .adt _, .adt _, hem, .adt ha => by
    simp only [Ty.hasNoRegions] at hem; have := llbc_eq_of_eqUpToRegions_of_hasNoRegions (.adt _) hem (.adt _) (.adt ha); cases this; rfl

private theorem llbc_adt_eq_of_eqUpToRegions_of_hasBorrows_false :
    ∀ s₁ : LLBC.AdtSpec, s₁.hasBorrows = Bool.false → adtSpecNoRawPtrRegions s₁ = Bool.true →
      ∀ s₂ : LLBC.AdtSpec, LLBC.AdtSpec.EqUpToRegions s₁ s₂ → s₁ = s₂ := by
  have hrec : ∀ τ₁ : LLBC.Ty, τ₁.hasBorrows = Bool.false → llbcTyNoRawPtrRegions τ₁ = Bool.true →
      ∀ τ₂ : LLBC.Ty, LLBC.Ty.EqUpToRegions τ₁ τ₂ → τ₁ = τ₂ :=
    @LLBC.Ty.rec
      (motive_1 := fun τs₁ => τs₁.hasBorrows = Bool.false → llbcTyListNoRawPtrRegions τs₁ = Bool.true → ∀ τs₂ : LLBC.TyList, LLBC.TyList.EqUpToRegions τs₁ τs₂ → τs₁ = τs₂)
      (motive_2 := fun s₁ => s₁.hasBorrows = Bool.false → adtSpecNoRawPtrRegions s₁ = Bool.true → ∀ s₂ : LLBC.AdtSpec, LLBC.AdtSpec.EqUpToRegions s₁ s₂ → s₁ = s₂)
      (motive_3 := fun τ₁ => τ₁.hasBorrows = Bool.false → llbcTyNoRawPtrRegions τ₁ = Bool.true → ∀ τ₂ : LLBC.Ty, LLBC.Ty.EqUpToRegions τ₁ τ₂ → τ₁ = τ₂)
      (fun _ _ _ h => by cases h; rfl)
      (fun _ _ ih₀ ih₁ hnb hnr _ h => by cases h with | cons ha hb =>
        simp only [LLBC.TyList.hasBorrows, Bool.or_eq_false_iff] at hnb; simp only [llbcTyListNoRawPtrRegions, Bool.and_eq_true] at hnr; rw [ih₀ hnb.1 hnr.1 _ ha, ih₁ hnb.2 hnr.2 _ hb])
      (fun _ _ _ _ _ _ _ iha hnb hnr _ h => by cases h with | @mk _ _ _ _ _ _ _ rs' _ hlen hargs =>
        simp only [LLBC.AdtSpec.hasBorrows_eq, LLBC.AdtSpec.regionArgs, LLBC.AdtSpec.typeArgs, Bool.or_eq_false_iff, Bool.not_eq_false', List.isEmpty_iff] at hnb
        simp only [adtSpecNoRawPtrRegions] at hnr; rcases hnb with ⟨rfl, ha⟩; have hrs₂ : rs' = [] := List.eq_nil_of_length_eq_zero hlen.symm; subst hrs₂; rw [iha ha hnr _ hargs])
      (fun _ _ _ h => by cases h; rfl) (fun _ _ _ h => by cases h; rfl) (fun _ _ _ h => by cases h; rfl)
      (fun _ _ ih₀ ih₁ hnb hnr _ h => by cases h with | pair ha hb =>
        simp only [LLBC.Ty.hasBorrows, Bool.or_eq_false_iff] at hnb; simp only [llbcTyNoRawPtrRegions, Bool.and_eq_true] at hnr; rw [ih₀ hnb.1 hnr.1 _ ha, ih₁ hnb.2 hnr.2 _ hb])
      (fun _ _ ih₀ ih₁ hnb hnr _ h => by cases h with | sum ha hb =>
        simp only [LLBC.Ty.hasBorrows, Bool.or_eq_false_iff] at hnb; simp only [llbcTyNoRawPtrRegions, Bool.and_eq_true] at hnr; rw [ih₀ hnb.1 hnr.1 _ ha, ih₁ hnb.2 hnr.2 _ hb])
      (fun _ _ _ hnb _ _ _ => by simp [LLBC.Ty.hasBorrows] at hnb) (fun _ _ _ hnb _ _ _ => by simp [LLBC.Ty.hasBorrows] at hnb)
      (fun _ _ _ hnr _ h => by cases h with | rawPtr ha => simp only [llbcTyNoRawPtrRegions] at hnr; rw [llbc_eq_of_eqUpToRegions_of_hasNoRegions _ hnr _ ha])
      (fun _ ih hnb hnr _ h => by cases h with | unsafeCell ha => simp only [LLBC.Ty.hasBorrows] at hnb; simp only [llbcTyNoRawPtrRegions] at hnr; rw [ih hnb hnr _ ha])
      (fun _ ih hnb hnr _ h => by cases h with | adt ha => simp only [LLBC.Ty.hasBorrows] at hnb; simp only [llbcTyNoRawPtrRegions] at hnr; rw [ih hnb hnr _ ha])
  intro s₁ hnb hnr s₂ ha; have := hrec (.adt s₁) hnb hnr (.adt s₂) (.adt ha); cases this; rfl

private theorem eq_of_eqUpToRegions_of_hasBorrows_false :
    ∀ {τ₁ τ₂ : Ty}, τ₁.hasBorrows = Bool.false → τ₁.noRawPtrRegions = Bool.true → EqUpToRegions τ₁ τ₂ → τ₁ = τ₂
  | .bool, .bool, _, _, _ | .int, .int, _, _, _ | .unit, .unit, _, _, _ => rfl
  | .pair _ _, .pair _ _, hnb, hnr, .pair h₀ h₁ | .sum _ _, .sum _ _, hnb, hnr, .sum h₀ h₁ => by
    simp only [Ty.hasBorrows, Bool.or_eq_false_iff] at hnb; simp only [Ty.noRawPtrRegions, Bool.and_eq_true] at hnr
    rw [eq_of_eqUpToRegions_of_hasBorrows_false hnb.1 hnr.1 h₀, eq_of_eqUpToRegions_of_hasBorrows_false hnb.2 hnr.2 h₁]
  | .ref _ _, _, hnb, _, _ | .refMut _ _, _, hnb, _, _ => by simp [Ty.hasBorrows] at hnb
  | .rawPtr _, .rawPtr _, _, hnr, .rawPtr h₀ => by simp only [Ty.noRawPtrRegions] at hnr; rw [eq_of_eqUpToRegions_of_hasNoRegions hnr h₀]
  | .unsafeCell _, .unsafeCell _, hnb, hnr, .unsafeCell h₀ => by
    simp only [Ty.hasBorrows] at hnb; simp only [Ty.noRawPtrRegions] at hnr; rw [eq_of_eqUpToRegions_of_hasBorrows_false hnb hnr h₀]
  | .adt _, .adt _, hnb, hnr, .adt ha => by
    simp only [Ty.hasBorrows] at hnb; simp only [Ty.noRawPtrRegions] at hnr; rw [llbc_adt_eq_of_eqUpToRegions_of_hasBorrows_false _ hnb hnr _ ha]

private theorem llbc_eqUpToRegions_hasNoRegions : ∀ t₁ t₂ : LLBC.Ty, LLBC.Ty.EqUpToRegions t₁ t₂ → llbcHasNoRegions t₁ = llbcHasNoRegions t₂ :=
  @LLBC.Ty.rec
    (motive_1 := fun a => ∀ b, LLBC.TyList.EqUpToRegions a b → llbcListHasNoRegions a = llbcListHasNoRegions b)
    (motive_2 := fun a => ∀ b, LLBC.AdtSpec.EqUpToRegions a b → llbcAdtHasNoRegions a = llbcAdtHasNoRegions b)
    (motive_3 := fun a => ∀ b, LLBC.Ty.EqUpToRegions a b → llbcHasNoRegions a = llbcHasNoRegions b)
    (fun _ h => by cases h; rfl) (fun _ _ ih₀ ih₁ _ h => by cases h with | cons ha hb => simp [llbcListHasNoRegions, ih₀ _ ha, ih₁ _ hb])
    (fun _ _ _ _ _ rs _ iha _ hb => by cases hb with | @mk _ _ _ _ _ _ _ rs' _ hlen hargs => simp only [llbcAdtHasNoRegions]; cases rs <;> cases rs' <;> simp at hlen ⊢ <;> exact iha _ hargs)
    (fun _ h => by cases h; rfl) (fun _ h => by cases h; rfl) (fun _ h => by cases h; rfl)
    (fun _ _ ih₀ ih₁ _ h => by cases h with | pair ha hb => simp [llbcHasNoRegions, ih₀ _ ha, ih₁ _ hb])
    (fun _ _ ih₀ ih₁ _ h => by cases h with | sum ha hb => simp [llbcHasNoRegions, ih₀ _ ha, ih₁ _ hb])
    (fun _ _ _ _ h => by cases h; rfl) (fun _ _ _ _ h => by cases h; rfl)
    (fun _ ih _ h => by cases h with | rawPtr ha => simp [llbcHasNoRegions, ih _ ha])
    (fun _ ih _ h => by cases h with | unsafeCell ha => simp [llbcHasNoRegions, ih _ ha])
    (fun _ ih _ h => by cases h with | adt hs => exact ih _ hs)

private theorem llbc_eqUpToRegions_tyNoRawPtrRegions : ∀ t₁ t₂ : LLBC.Ty, LLBC.Ty.EqUpToRegions t₁ t₂ → llbcTyNoRawPtrRegions t₁ = llbcTyNoRawPtrRegions t₂ :=
  @LLBC.Ty.rec
    (motive_1 := fun a => ∀ b, LLBC.TyList.EqUpToRegions a b → llbcTyListNoRawPtrRegions a = llbcTyListNoRawPtrRegions b)
    (motive_2 := fun a => ∀ b, LLBC.AdtSpec.EqUpToRegions a b → adtSpecNoRawPtrRegions a = adtSpecNoRawPtrRegions b)
    (motive_3 := fun a => ∀ b, LLBC.Ty.EqUpToRegions a b → llbcTyNoRawPtrRegions a = llbcTyNoRawPtrRegions b)
    (fun _ h => by cases h; rfl) (fun _ _ ih₀ ih₁ _ h => by cases h with | cons ha hb => simp [llbcTyListNoRawPtrRegions, ih₀ _ ha, ih₁ _ hb])
    (fun _ _ _ _ _ _ _ iha _ h => by cases h with | mk _ ha => exact iha _ ha)
    (fun _ h => by cases h; rfl) (fun _ h => by cases h; rfl) (fun _ h => by cases h; rfl)
    (fun _ _ ih₀ ih₁ _ h => by cases h with | pair ha hb => simp [llbcTyNoRawPtrRegions, ih₀ _ ha, ih₁ _ hb])
    (fun _ _ ih₀ ih₁ _ h => by cases h with | sum ha hb => simp [llbcTyNoRawPtrRegions, ih₀ _ ha, ih₁ _ hb])
    (fun _ _ ih _ h => by cases h with | ref _ _ ha => simpa [llbcTyNoRawPtrRegions] using ih _ ha)
    (fun _ _ ih _ h => by cases h with | refMut _ _ ha => simpa [llbcTyNoRawPtrRegions] using ih _ ha)
    (fun _ _ _ h => by cases h with | rawPtr ha => simpa [llbcTyNoRawPtrRegions] using llbc_eqUpToRegions_hasNoRegions _ _ ha)
    (fun _ ih _ h => by cases h with | unsafeCell ha => simpa [llbcTyNoRawPtrRegions] using ih _ ha)
    (fun _ ih _ h => by cases h with | adt hs => exact ih _ hs)

private theorem eqUpToRegions_hasNoRegions : ∀ {τ₁ τ₂ : Ty}, EqUpToRegions τ₁ τ₂ → τ₁.hasNoRegions = τ₂.hasNoRegions
  | .bool, .bool, _ | .int, .int, _ | .unit, .unit, _ | .ref _ _, .ref _ _, _ | .refMut _ _, .refMut _ _, _ => rfl
  | .pair _ _, .pair _ _, .pair h₀ h₁ | .sum _ _, .sum _ _, .sum h₀ h₁ => by simp [Ty.hasNoRegions, eqUpToRegions_hasNoRegions h₀, eqUpToRegions_hasNoRegions h₁]
  | .rawPtr _, .rawPtr _, .rawPtr h | .unsafeCell _, .unsafeCell _, .unsafeCell h => by simp [Ty.hasNoRegions, eqUpToRegions_hasNoRegions h]
  | .adt _, .adt _, .adt hs => llbc_eqUpToRegions_hasNoRegions (.adt _) (.adt _) (.adt hs)

private theorem eqUpToRegions_noRawPtrRegions : ∀ {τ₁ τ₂ : Ty}, EqUpToRegions τ₁ τ₂ → τ₁.noRawPtrRegions = τ₂.noRawPtrRegions
  | .bool, .bool, _ | .int, .int, _ | .unit, .unit, _ => rfl
  | .pair _ _, .pair _ _, .pair h₀ h₁ => by simp [Ty.noRawPtrRegions, eqUpToRegions_noRawPtrRegions h₀, eqUpToRegions_noRawPtrRegions h₁]
  | .sum _ _, .sum _ _, .sum h₀ h₁ => by simp [Ty.noRawPtrRegions, eqUpToRegions_noRawPtrRegions h₀, eqUpToRegions_noRawPtrRegions h₁]
  | .ref _ _, .ref _ _, .ref _ _ h => by simp [Ty.noRawPtrRegions, eqUpToRegions_noRawPtrRegions h]
  | .refMut _ _, .refMut _ _, .refMut _ _ h => by simp [Ty.noRawPtrRegions, eqUpToRegions_noRawPtrRegions h]
  | .unsafeCell _, .unsafeCell _, .unsafeCell h => by simp [Ty.noRawPtrRegions, eqUpToRegions_noRawPtrRegions h]
  | .rawPtr _, .rawPtr _, .rawPtr h => by simp [Ty.noRawPtrRegions, eqUpToRegions_hasNoRegions h]
  | .adt _, .adt _, .adt hs => llbc_eqUpToRegions_tyNoRawPtrRegions (.adt _) (.adt _) (.adt hs)

private theorem symTyMatchesShr_of_eqUpToRegions {τ₁ τ₂ : Ty} {v : LLBC.Val} {hv : DataVal}
    (heq : EqUpToRegions τ₁ τ₂) (hnr : τ₁.noRawPtrRegions = Bool.true)
    (h : SymTyMatchesShr τ₁ v hv) : SymTyMatchesShr τ₂ v hv := by
  induction h generalizing τ₂ with
  | bool b => cases heq; exact .bool b
  | int n => cases heq; exact .int n
  | unit => cases heq; exact .unit
  | rawPtr bi off _ => cases heq; exact .rawPtr bi off _
  | unsafeCell hsz hnb =>
    cases heq with | unsafeCell heq₀ =>
    simp only [Ty.noRawPtrRegions] at hnr
    exact .unsafeCell (hsz.trans (eqUpToRegions_sizeof_eq heq₀)) (fun hnb₂ => by
      have hnb₁ : _ := eqUpToRegions_hasBorrows heq₀ ▸ hnb₂
      have heq' := eq_of_eqUpToRegions_of_hasBorrows_false hnb₁ hnr heq₀
      subst heq'; exact hnb hnb₁)
  | @adt s s_llbc mv shrAux hadt hmv hnb =>
    cases heq with | @adt _ s' hadt₂ =>
    simp only [Ty.noRawPtrRegions] at hnr
    have hname : s.name = s'.name := by cases hadt₂; rfl
    rw [hname]
    exact .adt (hadt.trans hadt₂) hmv (fun hnb₂ => by
      have hnb₁ : s.hasBorrows = Bool.false := (eqUpToRegions_hasBorrows (.adt hadt₂)).trans hnb₂
      have hs := hnb hnb₁; subst hs
      exact llbc_adt_eq_of_eqUpToRegions_of_hasBorrows_false _ hnb₁ hnr _ hadt₂)
  | ref ht => cases heq with | ref _ _ heq₀ => exact .ref (eraseTyData_eq_of_eqUpToRegions heq₀ ▸ ht)
  | refMut his houter hnoshr hsz ht hplain hshr ih =>
    cases heq with | refMut _ _ heq₀ =>
    simp only [Ty.noRawPtrRegions] at hnr
    exact .refMut his houter hnoshr (hsz.trans (eqUpToRegions_sizeof_eq heq₀))
      (eraseTyData_eq_of_eqUpToRegions heq₀ ▸ ht) (fun hnb₂ => by
        have hnb₁ : _ := eqUpToRegions_hasBorrows heq₀ ▸ hnb₂
        have heq' := eq_of_eqUpToRegions_of_hasBorrows_false hnb₁ hnr heq₀
        subst heq'; exact hplain hnb₁)
      (fun hs => ih ((eqUpToRegions_hasBorrows heq₀).trans hs) heq₀ hnr)
  | pair _ _ ih₀ ih₁ =>
    cases heq with | pair heq₀ heq₁ =>
    simp only [Ty.noRawPtrRegions, Bool.and_eq_true] at hnr
    exact .pair (ih₀ heq₀ hnr.1) (ih₁ heq₁ hnr.2)
  | left _ hsz₁ ih =>
    cases heq with | sum heq₀ heq₁ =>
    simp only [Ty.noRawPtrRegions, Bool.and_eq_true] at hnr
    exact .left (ih heq₀ hnr.1) (hsz₁.trans (eqUpToRegions_sizeof_eq heq₁))
  | right _ hsz₀ ih =>
    cases heq with | sum heq₀ heq₁ =>
    simp only [Ty.noRawPtrRegions, Bool.and_eq_true] at hnr
    exact .right (ih heq₁ hnr.2) (hsz₀.trans (eqUpToRegions_sizeof_eq heq₀))

private theorem shrPlainValTy_llbc_props {τ : Ty} {u : LLBC.Val} {hv : DataVal}
    (h : ShrPlainValTy τ u hv) :
    u.isLLBC = Bool.true ∧ u.hasOuterLoan = Bool.false := by
  induction h with
  | bool _ | int _ | unit | rawPtr _ _ _ | unsafeCell _ _ _ | adt _ => exact ⟨rfl, rfl⟩
  | pair _ _ ih₀ ih₁ => simp [LLBC.Val.isLLBC, LLBC.Val.hasOuterLoan, ih₀, ih₁]
  | left _ _ ih => simp [LLBC.Val.isLLBC, LLBC.Val.hasOuterLoan, ih]
  | right _ _ ih => simp [LLBC.Val.isLLBC, LLBC.Val.hasOuterLoan, ih]

private theorem noBor_flatMut_and_hasTopRef : ∀ t : Ty, t.hasBorrows = Bool.false →
    t.hasTopRef = Bool.false ∧ t.flatMut = Bool.true := by
  intro t ht; induction t with
  | bool | int | unit | rawPtr _ => exact ⟨rfl, rfl⟩
  | pair _ _ ih₀ ih₁ | sum _ _ ih₀ ih₁ =>
    simp only [Ty.hasBorrows, Bool.or_eq_false_iff] at ht
    simp [Ty.hasTopRef, Ty.flatMut, (ih₀ ht.1).1, (ih₀ ht.1).2, (ih₁ ht.2).1, (ih₁ ht.2).2]
  | ref _ _ | refMut _ _ => simp [Ty.hasBorrows] at ht
  | unsafeCell _ => simp only [Ty.hasBorrows] at ht; simp [Ty.hasTopRef, Ty.flatMut, ht]
  | adt s =>
    simp only [Ty.hasBorrows, LLBC.AdtSpec.hasBorrows_eq, Bool.or_eq_false_iff, Bool.not_eq_false'] at ht
    simp [Ty.hasTopRef, Ty.flatMut, LLBC.AdtSpec.flatMut_eq, ht.2]

private theorem symTyMatchesShr_of_valMatchesLLBCShr {L : Loan → LLBC.Loan} {S : ShrCtx}
    {ρ : DataEnv} {S_sym : SymCtx} :
    ∀ {w : Val} {τ : Ty} {u_pl : LLBC.Val} {hv : DataVal},
      w.canTakeImmBor = Bool.true → τ.hasTopRef = Bool.false → τ.flatMut = Bool.true →
      τ.noRawPtrRegions = Bool.true → EqUpToRegions w.ty τ → u_pl.hasNoLoanShr = Bool.true →
      ValMatchesLLBCShr L S ρ w u_pl hv S_sym →
      SymTyMatchesShr τ u_pl hv ∧ u_pl.sizeof = τ.sizeof := by
  intro w; induction w with
  | lit l => intro τ u_pl hv hc htop hflat hnr heq hns hm; clear hc htop hflat hnr hns; rcases hm with ⟨rfl, rfl⟩; cases l <;> cases heq <;> exact ⟨by constructor, rfl⟩
  | rawPtr bi off τ_p => intro τ u_pl hv hc htop hflat hnr heq hns hm; clear hc htop hflat hnr hns; rcases hm with ⟨rfl, rfl⟩; cases heq; exact ⟨.rawPtr bi off _, rfl⟩
  | bot _ | loanMut _ _ | borrowRes _ _ | ignored _ => intro _ _ _ hc; simp [Val.canTakeImmBor] at hc
  | loanShr _ _ ih => intro τ u_pl hv hc htop hflat hnr heq hns hm; exact ih hc htop hflat hnr heq hns hm.2
  | borrowShr _ _ => intro τ _ _ _ htop _ _ heq; cases heq; simp [Ty.hasTopRef] at htop
  | sym _ τ_w =>
    intro τ u_pl hv _ _ _ hnr heq _ hm; rcases hm with ⟨_, hsp, hsz⟩
    exact ⟨symTyMatchesShr_of_eqUpToRegions heq ((eqUpToRegions_noRawPtrRegions heq).trans hnr) (SymTyMatchesShr.of_shrPlainValTy hsp),
      hsz.trans (eqUpToRegions_sizeof_eq heq)⟩
  | symB _ τ_w =>
    intro τ u_pl hv _ _ _ hnr heq _ hm; rcases hm with ⟨_, _, _, hsym, _, hsz⟩
    exact ⟨symTyMatchesShr_of_eqUpToRegions heq ((eqUpToRegions_noRawPtrRegions heq).trans hnr) hsym,
      hsz.trans (eqUpToRegions_sizeof_eq heq)⟩
  | left w₀ τ₁_w ih =>
    intro τ u_pl hv hc htop hflat hnr heq hns hm; cases heq with | sum heq₀ heq₁ =>
    simp only [Ty.hasTopRef, Bool.or_eq_false_iff] at htop; simp only [Ty.flatMut, Ty.noRawPtrRegions, Bool.and_eq_true] at hflat hnr
    rcases hm with ⟨u₀, _, hv₀, rfl, hsz₁, rfl, hm₀⟩
    obtain ⟨hs₀, hsz₀⟩ := ih (u_pl := u₀) hc htop.1 hflat.1 hnr.1 heq₀ hns hm₀
    have hsz₁' := hsz₁.trans (eqUpToRegions_sizeof_eq heq₁)
    exact ⟨.left hs₀ hsz₁', by simp [LLBC.Val.sizeof, Ty.sizeof, hsz₀, hsz₁']⟩
  | right w₁ τ₀_w ih =>
    intro τ u_pl hv hc htop hflat hnr heq hns hm; cases heq with | sum heq₀ heq₁ =>
    simp only [Ty.hasTopRef, Bool.or_eq_false_iff] at htop; simp only [Ty.flatMut, Ty.noRawPtrRegions, Bool.and_eq_true] at hflat hnr
    rcases hm with ⟨u₁, _, hv₁, rfl, hsz₀, rfl, hm₁⟩
    obtain ⟨hs₁, hsz₁⟩ := ih (u_pl := u₁) hc htop.2 hflat.2 hnr.2 heq₁ hns hm₁
    have hsz₀' := hsz₀.trans (eqUpToRegions_sizeof_eq heq₀)
    exact ⟨.right hs₁ hsz₀', by simp [LLBC.Val.sizeof, Ty.sizeof, hsz₁, hsz₀']⟩
  | pair w₀ w₁ ih₀ ih₁ =>
    intro τ u_pl hv hc htop hflat hnr heq hns hm; cases heq with | pair heq₀ heq₁ =>
    simp only [Val.canTakeImmBor, Ty.flatMut, Ty.noRawPtrRegions, Bool.and_eq_true] at hc hflat hnr
    simp only [Ty.hasTopRef, Bool.or_eq_false_iff] at htop
    rcases hm with ⟨u₀, u₁, hv₀, hv₁, rfl, rfl, hm₀, hm₁⟩; simp only [LLBC.Val.hasNoLoanShr, Bool.and_eq_true] at hns
    obtain ⟨hs₀, hsz₀⟩ := ih₀ hc.1 htop.1 hflat.1 hnr.1 heq₀ hns.1 hm₀
    obtain ⟨hs₁, hsz₁⟩ := ih₁ hc.2 htop.2 hflat.2 hnr.2 heq₁ hns.2 hm₁
    exact ⟨.pair hs₀ hs₁, by simp [LLBC.Val.sizeof, Ty.sizeof, hsz₀, hsz₁]⟩
  | borrowMut ℓ_w w_in ih =>
    intro τ u_pl hv hc _ hflat hnr heq hns hm; cases heq with | @refMut _ _ ρ_t τ_in heq_in =>
    simp only [Ty.flatMut, Bool.not_eq_true'] at hflat; simp only [Ty.noRawPtrRegions] at hnr
    rcases hm with ⟨u_in, rfl, hm_in⟩
    obtain ⟨htop_in, hflat_in⟩ := noBor_flatMut_and_hasTopRef τ_in hflat
    obtain ⟨hs_in, hsz_in⟩ := ih (u_pl := u_in) hc htop_in hflat_in hnr heq_in hns hm_in
    have hsp := SymTyMatchesShr.to_shrPlainValTy hs_in hflat
    obtain ⟨his, houter⟩ := shrPlainValTy_llbc_props hsp
    exact ⟨.refMut his houter hns hsz_in hs_in.valHasType (fun _ => hsp) (fun _ => hs_in), rfl⟩

private theorem ownPlainValTy_to_symTyMatchesOwn_of_eqUpToRegions :
    ∀ {τ₁ τ₂ : Ty} {v : LLBC.Val} {hv : DataVal},
      OwnPlainValTy τ₁ v hv → EqUpToRegions τ₁ τ₂ → τ₂.noRawPtrRegions = Bool.true →
      SymTyMatchesOwn τ₂ v hv ∧ symShrLeaves τ₂ v hv = [] ∧ v.sizeof = τ₂.sizeof
  | .bool, .bool, _, _, h, _, _ => by cases h with | bool b => exact ⟨.bool b, rfl, rfl⟩
  | .int, .int, _, _, h, _, _ => by cases h with | int n => exact ⟨.int n, rfl, rfl⟩
  | .unit, .unit, _, _, h, _, _ => by cases h; exact ⟨.unit, rfl, rfl⟩
  | .rawPtr _, .rawPtr _, _, _, h, _, _ => by cases h with | rawPtr bi off _ => exact ⟨.rawPtr bi off _, rfl, rfl⟩
  | .unsafeCell τ₀, .unsafeCell τ', _, _, h, .unsafeCell heq₀, hnr => by
    cases h with | unsafeCell hlen =>
    simp only [Ty.noRawPtrRegions] at hnr
    have hnr₀ : τ₀.noRawPtrRegions = Bool.true := (eqUpToRegions_noRawPtrRegions heq₀).trans hnr
    refine ⟨.unsafeCell ((sizeof_toLLBCTy τ₀).trans (eqUpToRegions_sizeof_eq heq₀))
      (hlen.trans (eqUpToRegions_sizeof_eq heq₀)) (fun hnb' => by
        have hnb₀ : τ₀.hasBorrows = Bool.false := (eqUpToRegions_hasBorrows heq₀).trans hnb'
        rw [eq_of_eqUpToRegions_of_hasBorrows_false hnb₀ hnr₀ heq₀]),
      rfl, by simp [LLBC.Val.sizeof, Ty.sizeof, eqUpToRegions_sizeof_eq heq₀]⟩
  | .adt s₀, .adt s', _, _, h, .adt hadt, hnr => by
    cases h with | adt hmv hlen =>
    simp only [Ty.noRawPtrRegions] at hnr
    have hnr₀ : adtSpecNoRawPtrRegions s₀ = Bool.true :=
      (llbc_eqUpToRegions_tyNoRawPtrRegions (.adt s₀) (.adt s') (.adt hadt)).trans hnr
    have hname : s₀.name = s'.name := by cases hadt; rfl
    have hsz_s : s₀.sizeof = s'.sizeof := by cases hadt; simp [LLBC.AdtSpec.sizeof]
    rw [hname]
    refine ⟨.adt hadt hmv hlen (fun hnb' => by
        have hnb₀ : s₀.hasBorrows = Bool.false :=
          (eqUpToRegions_hasBorrows (.adt hadt)).trans hnb'
        exact llbc_adt_eq_of_eqUpToRegions_of_hasBorrows_false _ hnb₀ hnr₀ _ hadt),
      rfl, by simp [LLBC.Val.sizeof, Ty.sizeof, hsz_s]⟩
  | .pair a₀ a₁, .pair b₀ b₁, _, _, .pair h₀ h₁, .pair heq₀ heq₁, hnr => by
    simp only [Ty.noRawPtrRegions, Bool.and_eq_true] at hnr
    obtain ⟨s₀, l₀, sz₀⟩ := ownPlainValTy_to_symTyMatchesOwn_of_eqUpToRegions h₀ heq₀ hnr.1
    obtain ⟨s₁, l₁, sz₁⟩ := ownPlainValTy_to_symTyMatchesOwn_of_eqUpToRegions h₁ heq₁ hnr.2
    exact ⟨.pair s₀ s₁, by simp [symShrLeaves, l₀, l₁], by simp [LLBC.Val.sizeof, Ty.sizeof, sz₀, sz₁]⟩
  | .sum a₀ a₁, .sum b₀ b₁, _, _, .left h₀ hsz₁, .sum heq₀ heq₁, hnr => by
    simp only [Ty.noRawPtrRegions, Bool.and_eq_true] at hnr
    obtain ⟨s₀, l₀, sz₀⟩ := ownPlainValTy_to_symTyMatchesOwn_of_eqUpToRegions h₀ heq₀ hnr.1
    exact ⟨.left s₀ (hsz₁.trans (eqUpToRegions_sizeof_eq heq₁)), by simpa [symShrLeaves] using l₀,
      by simp [LLBC.Val.sizeof, Ty.sizeof, sz₀, hsz₁, eqUpToRegions_sizeof_eq heq₁]⟩
  | .sum a₀ a₁, .sum b₀ b₁, _, _, .right h₁ hsz₀, .sum heq₀ heq₁, hnr => by
    simp only [Ty.noRawPtrRegions, Bool.and_eq_true] at hnr
    obtain ⟨s₁, l₁, sz₁⟩ := ownPlainValTy_to_symTyMatchesOwn_of_eqUpToRegions h₁ heq₁ hnr.2
    exact ⟨.right s₁ (hsz₀.trans (eqUpToRegions_sizeof_eq heq₀)), by simpa [symShrLeaves] using l₁,
      by simp [LLBC.Val.sizeof, Ty.sizeof, sz₁, hsz₀, eqUpToRegions_sizeof_eq heq₀]⟩

private theorem mutBorrowPayloadsPlain_of_isPlainVal {w : Val} (h : w.isPlainVal = Bool.true) :
    w.mutBorrowPayloadsPlain = Bool.true := by
  induction w with
  | lit _ | rawPtr _ _ _ | sym _ _ => rfl
  | left u _ ih | right u _ ih => exact ih h
  | pair a b iha ihb => simp only [Val.isPlainVal, Bool.and_eq_true] at h; exact Bool.and_eq_true _ _ |>.mpr ⟨iha h.1, ihb h.2⟩
  | _ => simp [Val.isPlainVal] at h

private theorem noRefInRef_of_hasBorrows_false : ∀ {t : Ty}, t.hasBorrows = Bool.false →
    t.noRefInRef = Bool.true
  | .bool, _ | .int, _ | .unit, _ | .rawPtr _, _ => rfl
  | .ref _ _, h | .refMut _ _, h => by simp [Ty.hasBorrows] at h
  | .pair t₀ t₁, h | .sum t₀ t₁, h => by
    simp only [Ty.hasBorrows, Bool.or_eq_false_iff] at h
    simp [Ty.noRefInRef, noRefInRef_of_hasBorrows_false h.1, noRefInRef_of_hasBorrows_false h.2]
  | .unsafeCell t₀, h => by
    simp only [Ty.hasBorrows] at h; simp [Ty.noRefInRef, noRefInRef_of_hasBorrows_false h]
  | .adt _, h => by simp only [Ty.hasBorrows] at h; simp [Ty.noRefInRef]

private theorem ownPlainValTy_llbc_props {t : Ty} {u : LLBC.Val} {d : DataVal}
    (hop : OwnPlainValTy t u d) :
    u.isLLBC = Bool.true ∧ u.hasOuterLoan = Bool.false ∧ u.hasNoLoanShr = Bool.true := by
  induction hop with
  | bool _ | int _ | unit | rawPtr _ _ _ | unsafeCell _ | adt _ _ => exact ⟨rfl, rfl, rfl⟩
  | pair _ _ ih₀ ih₁ => simp [LLBC.Val.isLLBC, LLBC.Val.hasOuterLoan, LLBC.Val.hasNoLoanShr, ih₀, ih₁]
  | left _ _ ih | right _ _ ih => simp [LLBC.Val.isLLBC, LLBC.Val.hasOuterLoan, LLBC.Val.hasNoLoanShr, ih]

private theorem symShrLeaves_eq_nil_of_hasBorrows_false :
    ∀ {t : Ty} {u : LLBC.Val} {d : DataVal}, t.hasBorrows = Bool.false → symShrLeaves t u d = []
  | .bool, _, _, _ | .int, _, _, _ | .unit, _, _, _ | .rawPtr _, _, _, _
  | .unsafeCell _, _, _, _ | .adt _, _, _, _ => by
    rename_i u d _; cases u <;> cases d <;> rfl
  | .ref _ _, _, _, h | .refMut _ _, _, _, h => by simp [Ty.hasBorrows] at h
  | .pair t₀ t₁, u, d, h => by
    simp only [Ty.hasBorrows, Bool.or_eq_false_iff] at h
    cases u <;> cases d <;> simp [symShrLeaves] <;>
      simp [symShrLeaves_eq_nil_of_hasBorrows_false h.1, symShrLeaves_eq_nil_of_hasBorrows_false h.2]
  | .sum t₀ t₁, u, d, h => by
    simp only [Ty.hasBorrows, Bool.or_eq_false_iff] at h
    cases u <;> cases d <;> simp [symShrLeaves]
    · exact symShrLeaves_eq_nil_of_hasBorrows_false h.1
    · exact symShrLeaves_eq_nil_of_hasBorrows_false h.2

private theorem shrPlainValTy_symShrLeaves_and_splitShrFor {τ : Ty} {u : LLBC.Val} {hv : DataVal}
    (h : ShrPlainValTy τ u hv) :
    symShrLeaves τ u hv = [] ∧ splitShrFor τ u [] = some ([], []) := by
  induction h with
  | bool _ | int _ | unit | rawPtr _ _ _ | unsafeCell _ _ _ | adt _ =>
    simp [symShrLeaves, splitShrFor]
  | pair _ _ ih₀ ih₁ =>
    simp [symShrLeaves, splitShrFor, splitShrListFor_pair,
      show splitShrListFor (fun x : LLBC.Loan × PosFrac × LLBC.Val => x.2.2) _ _ [] = some ([], []) from ih₀.2,
      show splitShrListFor (fun x : LLBC.Loan × PosFrac × LLBC.Val => x.2.2) _ _ [] = some ([], []) from ih₁.2,
      ih₀.1, ih₁.1]
  | left _ _ ih =>
    simp [symShrLeaves, splitShrFor, splitShrListFor_sum_left,
      show splitShrListFor (fun x : LLBC.Loan × PosFrac × LLBC.Val => x.2.2) _ _ [] = some ([], []) from ih.2,
      ih.1]
  | right _ _ ih =>
    simp [symShrLeaves, splitShrFor, splitShrListFor_sum_right,
      show splitShrListFor (fun x : LLBC.Loan × PosFrac × LLBC.Val => x.2.2) _ _ [] = some ([], []) from ih.2,
      ih.1]

private theorem symShrLeaves_and_splitShrFor_of_noTopRef_flatMut :
    ∀ {τ : Ty} {u : LLBC.Val} {hv : DataVal},
      τ.hasTopRef = Bool.false → τ.flatMut = Bool.true → SymTyMatchesShr τ u hv →
      symShrLeaves τ u hv = [] ∧ splitShrFor τ u [] = some ([], []) := by
  intro τ u hv htop hflat hm
  induction hm with
  | bool _ | int _ | unit | rawPtr _ _ _ | unsafeCell _ _ | adt _ _ _ =>
    simp [symShrLeaves, splitShrFor]
  | ref _ => simp [Ty.hasTopRef] at htop
  | refMut _ _ _ _ _ hplain _ =>
    simp only [Ty.flatMut, Bool.not_eq_true'] at hflat
    have hp := shrPlainValTy_symShrLeaves_and_splitShrFor (hplain hflat)
    dsimp only [symShrLeaves, splitShrFor]
    rw [splitShrListFor_refMut_borrowMut]
    cases τ.hasShrBorrows <;> simp [hp.1, show splitShrListFor (fun x : LLBC.Loan × PosFrac × LLBC.Val => x.2.2) _ _ [] = some ([], []) from hp.2]
  | pair _ _ ih₀ ih₁ =>
    simp only [Ty.hasTopRef, Bool.or_eq_false_iff] at htop
    simp only [Ty.flatMut, Bool.and_eq_true] at hflat
    have h0 := ih₀ htop.1 hflat.1
    have h1 := ih₁ htop.2 hflat.2
    simp [symShrLeaves, splitShrFor, splitShrListFor_pair, h0.1, h1.1,
      show splitShrListFor (fun x : LLBC.Loan × PosFrac × LLBC.Val => x.2.2) _ _ [] = some ([], []) from h0.2,
      show splitShrListFor (fun x : LLBC.Loan × PosFrac × LLBC.Val => x.2.2) _ _ [] = some ([], []) from h1.2]
  | left _ _ ih =>
    simp only [Ty.hasTopRef, Bool.or_eq_false_iff] at htop
    simp only [Ty.flatMut, Bool.and_eq_true] at hflat
    have h0 := ih htop.1 hflat.1
    simp [symShrLeaves, splitShrFor, splitShrListFor_sum_left, h0.1,
      show splitShrListFor (fun x : LLBC.Loan × PosFrac × LLBC.Val => x.2.2) _ _ [] = some ([], []) from h0.2]
  | right _ _ ih =>
    simp only [Ty.hasTopRef, Bool.or_eq_false_iff] at htop
    simp only [Ty.flatMut, Bool.and_eq_true] at hflat
    have h1 := ih htop.2 hflat.2
    simp [symShrLeaves, splitShrFor, splitShrListFor_sum_right, h1.1,
      show splitShrListFor (fun x : LLBC.Loan × PosFrac × LLBC.Val => x.2.2) _ _ [] = some ([], []) from h1.2]

private theorem toSymbolicWithBorrows_prep {γt : LLBC.ThreadId} {L : Loan → LLBC.Loan} {S : ShrCtx}
    {ρ : DataEnv} {S_sym : SymCtx} :
    ∀ {v : Val} {τ : Ty} {v_llbc : LLBC.Val} {hv : DataVal} {fb fl : FracMap},
      v.canMove = Bool.true → v.hasNoSymB = Bool.true → v.mutBorrowPayloadsPlain = Bool.true →
      τ.flatMut = Bool.true → τ.noRawPtrRegions = Bool.true → τ.noRefInRef = Bool.true →
      EqUpToRegions v.ty τ →
      (∀ ℓ, v.containsBorrowShrRes ℓ = Bool.true →
        ∃ w_shr τ_ref u_pl hv_s, w_shr.canTakeImmBor = Bool.true ∧ EqUpToRegions w_shr.ty τ_ref ∧
          v.badBorrowShrResTy ℓ τ_ref = 0 ∧ S ℓ = some (u_pl, hv_s) ∧ u_pl.hasNoLoanShr = Bool.true ∧
          ValMatchesLLBCShr L S ρ w_shr u_pl hv_s S_sym) →
      OwnValLoanFrac (GF := GF) γt L S ρ fb fl v v_llbc hv S_sym ⊢
        ∃ xs : List ShrOrigEntry,
          ⌜SymTyMatchesOwn τ v_llbc hv ∧ SymShrTokMatch (shrOfEntries xs) (symShrLeaves τ v_llbc hv) ∧
           v_llbc.sizeof = τ.sizeof ∧ fb = fracOfEntries xs ∧ fl = FracMap.empty ∧
           borrowMutLLBCMatch L v v_llbc ∧ ∀ p ∈ xs, L p.1 = p.2.1 ∧ S p.1 = some (p.2.2.2.1, p.2.2.2.2)⌝ ∗
          symRawShrTokBag γt (shrOfEntries xs) := by
  intro v; induction v with
  | lit l =>
    intro τ _ _ _ _ _ _ _ _ _ _ heq _; cases l <;> cases heq <;> (
      dsimp only [OwnValLoanFrac]; iintro %⟨rfl, rfl, rfl, rfl⟩; iexists []; isplitl []
      · ipureintro; exact ⟨by constructor, by simp [shrOfEntries, symShrLeaves], rfl, rfl, rfl, trivial, fun _ h => (nomatch h)⟩
      · simp only [shrOfEntries, List.map_nil, symRawShrTokBag]; ipureintro; trivial)
  | rawPtr bi off τ_p =>
    intro τ _ _ _ _ _ _ _ _ _ _ heq _; cases heq; dsimp only [OwnValLoanFrac]; iintro %⟨rfl, rfl, rfl, rfl⟩; iexists []; isplitl []
    · ipureintro; exact ⟨.rawPtr bi off _, by simp [shrOfEntries, symShrLeaves], rfl, rfl, rfl, trivial, fun _ h => (nomatch h)⟩
    · simp only [shrOfEntries, List.map_nil, symRawShrTokBag]; ipureintro; trivial
  | sym σ τ_s =>
    intro τ _ _ _ _ _ _ _ _ hnr _ heq _; dsimp only [OwnValLoanFrac]; iintro ⟨%hρ, %hp, %hsz, %hfb, %hfl⟩
    obtain ⟨hm, htok, hsz'⟩ := ownPlainValTy_to_symTyMatchesOwn_of_eqUpToRegions hp heq hnr
    iexists []; isplitl []
    · ipureintro; exact ⟨hm, by simp [shrOfEntries, htok], hsz', hfb, hfl, trivial, fun _ h => (nomatch h)⟩
    · simp only [shrOfEntries, List.map_nil, symRawShrTokBag]; ipureintro; trivial
  | bot _ | loanMut _ _ | loanShr _ _ | borrowRes _ _ | ignored _ =>
    intro _ _ _ _ _ hm; simp [Val.canMove, Val.canTakeMutBor] at hm
  | symB _ _ => intro _ _ _ _ _ _ hn; simp [Val.hasNoSymB] at hn
  | left w τ₁_w ih =>
    intro τ _ _ _ _ hm hn hmp hflat hnr hnoRef heq hshr; cases heq with | sum heq₀ heq₁ =>
    simp only [Ty.flatMut, Ty.noRawPtrRegions, Ty.noRefInRef, Bool.and_eq_true] at hflat hnr hnoRef
    dsimp only [OwnValLoanFrac]; iintro ⟨%v₀, %τ₁_llbc, %hv₀, %⟨rfl, hsz₁, rfl⟩, Hv₀⟩
    icases ih hm hn hmp hflat.1 hnr.1 hnoRef.1 heq₀ (fun ℓ hc => hshr ℓ hc) $$ Hv₀ with ⟨%xs, ⟨%hm₀, %htok₀, %hsz₀, %hfb, %hfl, %hbm₀, %hxs⟩, Hbag⟩
    have hsz₁' := hsz₁.trans (eqUpToRegions_sizeof_eq heq₁); iexists xs; isplitl []
    · ipureintro; exact ⟨.left hm₀ hsz₁', by simpa [symShrLeaves] using htok₀, by simp [LLBC.Val.sizeof, Ty.sizeof, hsz₀, hsz₁'], hfb, hfl, hbm₀, hxs⟩
    · iexact Hbag
  | right w τ₀_w ih =>
    intro τ _ _ _ _ hm hn hmp hflat hnr hnoRef heq hshr; cases heq with | sum heq₀ heq₁ =>
    simp only [Ty.flatMut, Ty.noRawPtrRegions, Ty.noRefInRef, Bool.and_eq_true] at hflat hnr hnoRef
    dsimp only [OwnValLoanFrac]; iintro ⟨%v₁, %τ₀_llbc, %hv₁, %⟨rfl, hsz₀, rfl⟩, Hv₁⟩
    icases ih hm hn hmp hflat.2 hnr.2 hnoRef.2 heq₁ (fun ℓ hc => hshr ℓ hc) $$ Hv₁ with ⟨%xs, ⟨%hm₁, %htok₁, %hsz₁, %hfb, %hfl, %hbm₁, %hxs⟩, Hbag⟩
    have hsz₀' := hsz₀.trans (eqUpToRegions_sizeof_eq heq₀); iexists xs; isplitl []
    · ipureintro; exact ⟨.right hm₁ hsz₀', by simpa [symShrLeaves] using htok₁, by simp [LLBC.Val.sizeof, Ty.sizeof, hsz₁, hsz₀'], hfb, hfl, hbm₁, hxs⟩
    · iexact Hbag
  | pair v₀ v₁ ih₀ ih₁ =>
    intro τ _ _ _ _ hm hn hmp hflat hnr hnoRef heq hshr; cases heq with | pair heq₀ heq₁ =>
    simp only [Val.canMove, Val.canTakeMutBor, Val.hasNoSymB, Val.mutBorrowPayloadsPlain, Ty.flatMut, Ty.noRawPtrRegions, Ty.noRefInRef, Bool.and_eq_true] at hm hn hmp hflat hnr hnoRef
    dsimp only [OwnValLoanFrac]; iintro ⟨%u₀, %u₁, %hv₀, %hv₁, %fb₀, %fb₁, %fl₀, %fl₁, %⟨rfl, rfl, rfl, rfl⟩, Hv₀, Hv₁⟩
    have hshr₀ : ∀ ℓ, v₀.containsBorrowShrRes ℓ = Bool.true → ∃ w_shr τ_ref u_pl hv_s, w_shr.canTakeImmBor = Bool.true ∧ EqUpToRegions w_shr.ty τ_ref ∧
        v₀.badBorrowShrResTy ℓ τ_ref = 0 ∧ S ℓ = some (u_pl, hv_s) ∧ u_pl.hasNoLoanShr = Bool.true ∧ ValMatchesLLBCShr L S ρ w_shr u_pl hv_s S_sym := fun ℓ hc => by
      obtain ⟨ws, τr, up, hs, c1, c3, hb, c4, c5, c6⟩ := hshr ℓ (by simp [Val.containsBorrowShrRes, hc])
      exact ⟨ws, τr, up, hs, c1, c3, Nat.eq_zero_of_add_eq_zero_right (by simpa [Val.badBorrowShrResTy] using hb), c4, c5, c6⟩
    have hshr₁ : ∀ ℓ, v₁.containsBorrowShrRes ℓ = Bool.true → ∃ w_shr τ_ref u_pl hv_s, w_shr.canTakeImmBor = Bool.true ∧ EqUpToRegions w_shr.ty τ_ref ∧
        v₁.badBorrowShrResTy ℓ τ_ref = 0 ∧ S ℓ = some (u_pl, hv_s) ∧ u_pl.hasNoLoanShr = Bool.true ∧ ValMatchesLLBCShr L S ρ w_shr u_pl hv_s S_sym := fun ℓ hc => by
      obtain ⟨ws, τr, up, hs, c1, c3, hb, c4, c5, c6⟩ := hshr ℓ (by simp [Val.containsBorrowShrRes, hc])
      exact ⟨ws, τr, up, hs, c1, c3, Nat.eq_zero_of_add_eq_zero_left (by simpa [Val.badBorrowShrResTy] using hb), c4, c5, c6⟩
    icases ih₀ hm.1 hn.1 hmp.1 hflat.1 hnr.1 hnoRef.1 heq₀ hshr₀ $$ Hv₀ with ⟨%xs₀, ⟨%hm₀, %htok₀, %hsz₀, %hfb₀, %hfl₀, %hbm₀, %hxs₀⟩, Hbag₀⟩
    icases ih₁ hm.2 hn.2 hmp.2 hflat.2 hnr.2 hnoRef.2 heq₁ hshr₁ $$ Hv₁ with ⟨%xs₁, ⟨%hm₁, %htok₁, %hsz₁, %hfb₁, %hfl₁, %hbm₁, %hxs₁⟩, Hbag₁⟩
    iexists (xs₀ ++ xs₁); isplitl []
    · ipureintro; refine ⟨.pair hm₀ hm₁, by rw [shrOfEntries_append]; exact htok₀.append htok₁, by simp [LLBC.Val.sizeof, Ty.sizeof, hsz₀, hsz₁],
        by rw [fracOfEntries_append, hfb₀, hfb₁], by simp [hfl₀, hfl₁, FracMap.add_empty], ⟨hbm₀, hbm₁⟩, fun p hp => (List.mem_append.mp hp).elim (hxs₀ p) (hxs₁ p)⟩
    · rw [shrOfEntries_append]; iapply (symRawShrTokBag_append γt (shrOfEntries xs₀) (shrOfEntries xs₁)).mpr; iframe Hbag₀ Hbag₁
  | borrowShr ℓ τ_w =>
    intro τ _ hv _ _ _ _ _ hflat hnr hnoRef heq hshr; cases heq with | @ref _ r_t _ τ_b heq_b =>
    simp only [Ty.flatMut, Ty.noRawPtrRegions, Ty.noRefInRef, Bool.and_eq_true, Bool.not_eq_true'] at hflat hnr hnoRef
    dsimp only [OwnValLoanFrac]; iintro ⟨%q, %a_pl, %u_pl, %hv_s, %hp, Hshr, #Haddr⟩; rcases hp with ⟨rfl, hS, rfl, rfl, rfl⟩
    obtain ⟨w_shr, τ_ref, u_pl', hv_s', hcan, heq_w, hbad, hS', hnoshr', hval⟩ := hshr ℓ (by simp [Val.containsBorrowShrRes])
    rw [hS] at hS'; cases hS'
    have heq_wref : EqUpToRegions τ_w τ_ref := by
      simp only [Val.badBorrowShrResTy, beq_self_eq_true, Bool.true_and] at hbad
      cases hd : decide (EqUpToRegions τ_w τ_ref) <;> simp [hd] at hbad; exact of_decide_eq_true hd
    obtain ⟨hsym_shr, hsz_shr⟩ := symTyMatchesShr_of_valMatchesLLBCShr hcan hnoRef.1 hflat hnr
      (eqUpToRegions_trans heq_w (eqUpToRegions_trans (eqUpToRegions_symm heq_wref) heq_b)) hnoshr' hval
    obtain ⟨hl_nil, hsp_nil⟩ := symShrLeaves_and_splitShrFor_of_noTopRef_flatMut hnoRef.1 hflat hsym_shr
    iexists [(ℓ, L ℓ, q, u_pl, hv)]; isplitl []
    · ipureintro; exact ⟨.ref hsym_shr.valHasType,
        by cases hhs : τ_b.hasRef <;> simp [shrOfEntries, symShrLeaves, hhs, hsym_shr, hsz_shr, hl_nil, hsp_nil],
        rfl, (FracMap.add_empty _).symm, rfl, trivial,
        fun p hp => by rcases List.mem_singleton.mp hp with rfl; exact ⟨rfl, hS⟩⟩
    · simp only [shrOfEntries, List.map_cons, List.map_nil, symRawShrTokBag, symRawShrTok]
      isplitl [Hshr]; · iexists a_pl; iframe Hshr Haddr
      · ipureintro; trivial
  | borrowMut ℓ w ih =>
    intro τ _ hv _ _ hm hn hmp hflat hnr _ heq _; cases heq with | @refMut _ r_t _ τ_b heq_b =>
    simp only [Ty.flatMut, Ty.noRawPtrRegions, Bool.not_eq_true'] at hflat hnr
    have hp_w : w.isPlainVal = Bool.true := hmp; have hno_w := isPlainVal_noRefs hp_w
    dsimp only [OwnValLoanFrac]; iintro ⟨%v_in, %rfl, Hw⟩; obtain ⟨_, hflat_b⟩ := noBor_flatMut_and_hasTopRef τ_b hflat
    icases ih hm hn (mutBorrowPayloadsPlain_of_isPlainVal hp_w) hflat_b hnr (noRefInRef_of_hasBorrows_false hflat)
      heq_b (fun ℓ' hc => by rw [hno_w.1 ℓ'] at hc; cases hc) $$ Hw with ⟨%xs, ⟨%hm_in, %htok_in, %hsz_in, %hfb_in, %hfl_in, _, _⟩, Hbag⟩
    have hplain_in := hm_in.to_ownPlainValTy hflat; obtain ⟨his, houter, hnoshr⟩ := ownPlainValTy_llbc_props hplain_in
    have hlnil := symShrLeaves_eq_nil_of_hasBorrows_false hflat (u := v_in) (d := hv)
    have hxs_nil : xs = [] := by
      rw [hlnil, SymShrTokMatch.nil_iff] at htok_in
      exact List.map_eq_nil_iff.mp htok_in
    subst hxs_nil; iexists []; isplitl []
    · ipureintro; exact ⟨.refMut his houter hnoshr hsz_in hm_in.valHasType (fun _ => hplain_in) (fun _ => hm_in),
        by cases hhs : τ_b.hasRef <;> simp [shrOfEntries, symShrLeaves, hhs, hlnil], rfl, hfb_in, hfl_in, rfl, fun _ h => (nomatch h)⟩
    · iexact Hbag

private theorem ne_of_mem_erase {α : Type} [DecidableEq α] {a : α} :
    ∀ {xs : List α}, xs.Nodup → ∀ {r : α}, r ∈ xs.erase a → r ≠ a
  | [], _, _, hr => by cases hr
  | x :: xs, hnd, r, hr => by
    simp only [List.nodup_cons] at hnd
    by_cases hxa : x = a
    · subst hxa
      simp only [List.erase_cons_head] at hr
      intro heq; exact hnd.1 (heq ▸ hr)
    · have hb : (x == a) = Bool.false := beq_false_of_ne hxa
      have hr' : r = x ∨ r ∈ xs.erase a := by simpa [List.erase_cons, hb] using hr
      rcases hr' with rfl | htl
      · exact hxa
      · exact ne_of_mem_erase hnd.2 htl

private theorem bigSepL_extract_mem {α : Type} [DecidableEq α] {P : α → IProp GF} {xs : List α} {a : α} (_hnd : xs.Nodup) (hmem : a ∈ xs) :
    ([∗list] x ∈ xs, P x) ⊢ P a ∗ ([∗list] x ∈ xs.erase a, P x) := by
  iintro H; ihave Hperm := (BI.BigSepL.bigSepL_perm (List.perm_cons_erase hmem)).mp $$ H
  icases BI.BigSepL.bigSepL_cons.mp $$ Hperm with ⟨Ha, Hrest⟩; iframe Ha Hrest

private theorem projResShrCore_ref_self {allowAdt : Bool} {γt : LLBC.ThreadId} {ρ : RegionVar}
    {p : LLBC.Loan × PosFrac × LLBC.Val} {τ₀ : Ty} {v_llbc : LLBC.Val} :
    ProjResShrCore (GF := GF) allowAdt γt [ρ] [p] (.ref ρ τ₀) v_llbc ⊢ symRawShrTok γt p.1 p.2.1 p.2.2 := by
  rcases p with ⟨ℓ_pl, q, u_pl⟩
  rw [ProjResShrCore_ref]
  cases v_llbc with
  | borrowShr _ =>
    cases τ₀.hasRef
    · simp only [List.contains_cons, beq_self_eq_true, Bool.true_or, ↓reduceIte, Bool.false_eq_true]
      iintro ⟨_, Hraw⟩; iexact Hraw
    · simp only [List.contains_cons, beq_self_eq_true, Bool.true_or, ↓reduceIte]
      iintro ⟨⟨_, Hraw⟩, _⟩; iexact Hraw
  | _ =>
    cases τ₀.hasRef <;> simp <;> (iintro H; iexfalso; iexact H)

private theorem projResShrCore_distinctRegions_to_symRawShrTokBag_aux {γt : LLBC.ThreadId} :
    ∀ (n : Nat),
      (∀ {allowAdt : Bool} {τ : Ty} {v_llbc : LLBC.Val} {hv : DataVal} {shr : ShrList} {rs : List RegionVar},
        shr.length ≤ n →
        rs.Nodup → (∀ ρ ∈ τ.allRegions, ρ ∈ rs) →
        SymTyMatchesOwn τ v_llbc hv → SymShrTokMatch shr (symShrLeaves τ v_llbc hv) →
        ([∗list] r ∈ rs, ProjResShrCore (GF := GF) allowAdt γt [r] shr τ v_llbc) ⊢ symRawShrTokBag γt shr) ∧
      (∀ {allowAdt : Bool} {τ : Ty} {v_llbc : LLBC.Val} {hv : DataVal} {shr : ShrList} {rs : List RegionVar},
        shr.length ≤ n →
        rs.Nodup → (∀ ρ ∈ τ.allRegions, ρ ∈ rs) →
        SymTyMatchesShr τ v_llbc hv → SymShrTokMatch shr (symShrLeaves τ v_llbc hv) →
        ([∗list] r ∈ rs, ProjResShrCore (GF := GF) allowAdt γt [r] shr τ v_llbc) ⊢ symRawShrTokBag γt shr) := by
  intro n
  refine Nat.strongRecOn n (fun n ih_n => ?_)
  have hshr_part : ∀ {allowAdt : Bool} {τ : Ty} {v_llbc : LLBC.Val} {hv : DataVal} {shr : ShrList} {rs : List RegionVar},
      shr.length ≤ n → rs.Nodup → (∀ ρ ∈ τ.allRegions, ρ ∈ rs) →
      SymTyMatchesShr τ v_llbc hv → SymShrTokMatch shr (symShrLeaves τ v_llbc hv) →
      ([∗list] r ∈ rs, ProjResShrCore (GF := GF) allowAdt γt [r] shr τ v_llbc) ⊢ symRawShrTokBag γt shr := by
    intro allowAdt τ v_llbc hv shr rs hlen hnd hsub hm
    induction hm generalizing allowAdt shr rs with
    | bool _ | int _ | unit | rawPtr _ _ _ | unsafeCell _ _ | adt _ _ _ =>
      intro htok
      simp only [symShrLeaves, SymShrTokMatch.nil_iff] at htok
      subst htok; dsimp only [symRawShrTokBag]; iintro _; ipureintro; trivial
    | @ref ρ τ' ℓ hv' _ =>
      intro htok
      cases shr with
      | nil => simp [symShrLeaves] at htok
      | cons p rest =>
        rcases p with ⟨ℓ_pl, q, u_pl⟩
        simp only [symShrLeaves, SymShrTokMatch_cons_cons] at htok
        rcases htok with ⟨_, hshr_u, _, htail⟩
        iintro H
        icases bigSepL_extract_mem hnd (hsub ρ (by simp [Ty.allRegions])) $$ H with ⟨Hρ, Hrest_rs⟩
        cases hhs : τ'.hasRef
        · simp only [hhs, Bool.false_eq_true, ↓reduceIte, SymShrTokMatch.nil_iff] at htail
          subst htail
          ihave Hraw := projResShrCore_ref_self $$ Hρ
          dsimp only [symRawShrTokBag]; isplitl [Hraw]; · iexact Hraw
          · ipureintro; trivial
        · simp only [hhs, ↓reduceIte] at htail
          cases hsp : splitShrFor τ' u_pl rest with
          | none => rw [hsp] at htail; cases htail
          | some q_sp =>
            rcases q_sp with ⟨shr_sub, shr_after⟩
            rw [hsp] at htail; dsimp only at htail
            rcases htail with ⟨htok_sub, hafter⟩
            rw [SymShrTokMatch.nil_iff] at hafter; subst hafter
            have happ := (splitShrListFor_eq_some_append _ hsp).1
            rw [List.append_nil] at happ; subst happ
            have hlt : shr_sub.length < n := by simp at hlen; omega
            have Hρ' : ProjResShrCore (GF := GF) allowAdt γt [ρ] ((ℓ_pl, q, u_pl) :: shr_sub) (.ref ρ τ') (.borrowShr ℓ) ⊢
                symRawShrTok γt ℓ_pl q u_pl ∗ ProjResShrCore Bool.false γt [ρ] shr_sub τ' u_pl := by
              rw [ProjResShrCore_ref]; simp only [hhs, ↓reduceIte, List.contains_cons, beq_self_eq_true, Bool.true_or]
              iintro ⟨⟨_, Hraw⟩, Hp⟩; iframe Hraw Hp
            have Hother' : ([∗list] r ∈ rs.erase ρ, ProjResShrCore (GF := GF) allowAdt γt [r] ((ℓ_pl, q, u_pl) :: shr_sub) (.ref ρ τ') (.borrowShr ℓ)) ⊢
                ([∗list] r ∈ rs.erase ρ, ProjResShrCore Bool.false γt [r] shr_sub τ' u_pl) := by
              refine BI.BigSepL.bigSepL_mono (fun {_ r} hr => ?_)
              have hne : r ≠ ρ := ne_of_mem_erase hnd (List.mem_of_getElem? hr)
              have hc : ([r].contains ρ) = Bool.false := by simp [Ne.symm hne]
              rw [ProjResShrCore_ref]; simp only [hhs, ↓reduceIte, hc, Bool.false_eq_true]
              iintro ⟨_, Hp⟩; iexact Hp
            icases Hρ' $$ Hρ with ⟨Hraw, Hp_ρ⟩
            ihave Hp_other := Hother' $$ Hrest_rs
            ihave Hp_all : ([∗list] r ∈ rs, ProjResShrCore (GF := GF) Bool.false γt [r] shr_sub τ' u_pl) $$ [Hp_ρ Hp_other]
            · iapply (BI.BigSepL.bigSepL_perm (List.perm_cons_erase (hsub ρ (by simp [Ty.allRegions])))).mpr
              iapply BI.BigSepL.bigSepL_cons.mpr; iframe Hp_ρ Hp_other
            ihave Hbag_rest := (ih_n shr_sub.length hlt).2 (Nat.le_refl _) hnd
              (fun r hr => hsub r (by simp [Ty.allRegions, hr])) hshr_u htok_sub $$ Hp_all
            dsimp only [symRawShrTokBag]; iframe Hraw Hbag_rest
    | @refMut ρ τ_in ℓ u_in hv' _ _ _ _ _ _ _ ih_shr =>
      intro htok
      cases hhs : τ_in.hasRef
      · simp only [symShrLeaves, hhs, Bool.false_eq_true, ↓reduceIte, SymShrTokMatch.nil_iff] at htok
        subst htok; dsimp only [symRawShrTokBag]; iintro _; ipureintro; trivial
      · simp only [symShrLeaves, hhs, ↓reduceIte] at htok
        iintro H
        have H' : ([∗list] r ∈ rs, ProjResShrCore (GF := GF) allowAdt γt [r] shr (.refMut ρ τ_in) (.borrowMut ℓ u_in)) ⊢
            ([∗list] r ∈ rs, ProjResShrCore Bool.false γt [r] shr τ_in u_in) :=
          BI.BigSepL.bigSepL_mono (fun {_ _} _ => by rw [ProjResShrCore_refMut]; simp [hhs])
        ihave H'' := H' $$ H
        iapply (ih_shr (Ty.hasBorrows_of_hasRef hhs) hlen hnd (fun r hr => hsub r (by simp [Ty.allRegions, hr])) htok) $$ H''
    | @pair τ₀ τ₁ v₀ v₁ hv₀ hv₁ hm₀ hm₁ ih₀ ih₁ =>
      intro htok
      simp only [symShrLeaves, symShrTokMatch_append_iff] at htok
      obtain ⟨shr₀, shr₁, rfl, htok₀, htok₁⟩ := htok
      have hsp : splitShrFor τ₀ v₀ (shr₀ ++ shr₁) = some (shr₀, shr₁) :=
        splitShrListFor_append_right (rem := shr₁) _ (SymShrTokMatch_splitShrFor_eq_some_of_shr hm₀ htok₀)
      have hlen₀ : shr₀.length ≤ n := by simp at hlen; omega
      have hlen₁ : shr₁.length ≤ n := by simp at hlen; omega
      iintro H
      have hsplit : ([∗list] r ∈ rs, ProjResShrCore (GF := GF) allowAdt γt [r] (shr₀ ++ shr₁) (.pair τ₀ τ₁) (.pair v₀ v₁)) ⊢
          ([∗list] r ∈ rs, ProjResShrCore allowAdt γt [r] shr₀ τ₀ v₀) ∗
          ([∗list] r ∈ rs, ProjResShrCore allowAdt γt [r] shr₁ τ₁ v₁) := by
        refine (BI.BigSepL.bigSepL_mono (fun {_ _} _ => ?_)).trans BI.BigSepL.bigSepL_sep_eqv.1
        rw [ProjResShrCore_pair, hsp]
      icases hsplit $$ H with ⟨H₀, H₁⟩
      ihave Hb₀ := ih₀ hlen₀ hnd (fun ρ hρ => hsub ρ (by simp [Ty.allRegions, hρ])) htok₀ $$ H₀
      ihave Hb₁ := ih₁ hlen₁ hnd (fun ρ hρ => hsub ρ (by simp [Ty.allRegions, hρ])) htok₁ $$ H₁
      iapply (symRawShrTokBag_append γt shr₀ shr₁).mpr; iframe Hb₀ Hb₁
    | @left τ₀ τ₁ u τ₁_llbc _ hm₀ _ ih₀ =>
      intro htok; iintro H
      have H' : ([∗list] r ∈ rs, ProjResShrCore (GF := GF) allowAdt γt [r] shr (.sum τ₀ τ₁) (.left u τ₁_llbc)) ⊢
          ([∗list] r ∈ rs, ProjResShrCore allowAdt γt [r] shr τ₀ u) :=
        BI.BigSepL.bigSepL_mono (fun {_ _} _ => by rw [ProjResShrCore_sum_left])
      ihave H'' := H' $$ H
      iapply (ih₀ hlen hnd (fun ρ hρ => hsub ρ (by simp [Ty.allRegions, hρ])) (by simpa [symShrLeaves] using htok)) $$ H''
    | @right τ₀ τ₁ u τ₀_llbc _ hm₁ _ ih₁ =>
      intro htok; iintro H
      have H' : ([∗list] r ∈ rs, ProjResShrCore (GF := GF) allowAdt γt [r] shr (.sum τ₀ τ₁) (.right u τ₀_llbc)) ⊢
          ([∗list] r ∈ rs, ProjResShrCore allowAdt γt [r] shr τ₁ u) :=
        BI.BigSepL.bigSepL_mono (fun {_ _} _ => by rw [ProjResShrCore_sum_right])
      ihave H'' := H' $$ H
      iapply (ih₁ hlen hnd (fun ρ hρ => hsub ρ (by simp [Ty.allRegions, hρ])) (by simpa [symShrLeaves] using htok)) $$ H''
  refine ⟨?_, hshr_part⟩
  intro allowAdt τ v_llbc hv shr rs hlen hnd hsub hm
  induction hm generalizing allowAdt shr rs with
  | bool _ | int _ | unit | rawPtr _ _ _ | unsafeCell _ _ _ | adt _ _ _ _ =>
    intro htok
    simp only [symShrLeaves, SymShrTokMatch.nil_iff] at htok
    subst htok; dsimp only [symRawShrTokBag]; iintro _; ipureintro; trivial
  | @ref ρ τ' ℓ hv' _ =>
    intro htok
    cases shr with
    | nil => simp [symShrLeaves] at htok
    | cons p rest =>
      rcases p with ⟨ℓ_pl, q, u_pl⟩
      simp only [symShrLeaves, SymShrTokMatch_cons_cons] at htok
      rcases htok with ⟨_, hshr_u, _, htail⟩
      iintro H
      icases bigSepL_extract_mem hnd (hsub ρ (by simp [Ty.allRegions])) $$ H with ⟨Hρ, Hrest_rs⟩
      cases hhs : τ'.hasRef
      · simp only [hhs, Bool.false_eq_true, ↓reduceIte, SymShrTokMatch.nil_iff] at htail
        subst htail
        ihave Hraw := projResShrCore_ref_self $$ Hρ
        dsimp only [symRawShrTokBag]; isplitl [Hraw]; · iexact Hraw
        · ipureintro; trivial
      · simp only [hhs, ↓reduceIte] at htail
        cases hsp : splitShrFor τ' u_pl rest with
        | none => rw [hsp] at htail; cases htail
        | some q_sp =>
          rcases q_sp with ⟨shr_sub, shr_after⟩
          rw [hsp] at htail; dsimp only at htail
          rcases htail with ⟨htok_sub, hafter⟩
          rw [SymShrTokMatch.nil_iff] at hafter; subst hafter
          have happ := (splitShrListFor_eq_some_append _ hsp).1
          rw [List.append_nil] at happ; subst happ
          have hlt : shr_sub.length < n := by simp at hlen; omega
          have Hρ' : ProjResShrCore (GF := GF) allowAdt γt [ρ] ((ℓ_pl, q, u_pl) :: shr_sub) (.ref ρ τ') (.borrowShr ℓ) ⊢
              symRawShrTok γt ℓ_pl q u_pl ∗ ProjResShrCore Bool.false γt [ρ] shr_sub τ' u_pl := by
            rw [ProjResShrCore_ref]; simp only [hhs, ↓reduceIte, List.contains_cons, beq_self_eq_true, Bool.true_or]
            iintro ⟨⟨_, Hraw⟩, Hp⟩; iframe Hraw Hp
          have Hother' : ([∗list] r ∈ rs.erase ρ, ProjResShrCore (GF := GF) allowAdt γt [r] ((ℓ_pl, q, u_pl) :: shr_sub) (.ref ρ τ') (.borrowShr ℓ)) ⊢
              ([∗list] r ∈ rs.erase ρ, ProjResShrCore Bool.false γt [r] shr_sub τ' u_pl) := by
            refine BI.BigSepL.bigSepL_mono (fun {_ r} hr => ?_)
            have hne : r ≠ ρ := ne_of_mem_erase hnd (List.mem_of_getElem? hr)
            have hc : ([r].contains ρ) = Bool.false := by simp [Ne.symm hne]
            rw [ProjResShrCore_ref]; simp only [hhs, ↓reduceIte, hc, Bool.false_eq_true]
            iintro ⟨_, Hp⟩; iexact Hp
          icases Hρ' $$ Hρ with ⟨Hraw, Hp_ρ⟩
          ihave Hp_other := Hother' $$ Hrest_rs
          ihave Hp_all : ([∗list] r ∈ rs, ProjResShrCore (GF := GF) Bool.false γt [r] shr_sub τ' u_pl) $$ [Hp_ρ Hp_other]
          · iapply (BI.BigSepL.bigSepL_perm (List.perm_cons_erase (hsub ρ (by simp [Ty.allRegions])))).mpr
            iapply BI.BigSepL.bigSepL_cons.mpr; iframe Hp_ρ Hp_other
          ihave Hbag_rest := (ih_n shr_sub.length hlt).2 (Nat.le_refl _) hnd
            (fun r hr => hsub r (by simp [Ty.allRegions, hr])) hshr_u htok_sub $$ Hp_all
          dsimp only [symRawShrTokBag]; iframe Hraw Hbag_rest
  | @refMut ρ τ_in ℓ v_in hv' _ _ _ _ _ _ _ ih_own =>
    intro htok
    cases hhs : τ_in.hasRef
    · simp only [symShrLeaves, hhs, Bool.false_eq_true, ↓reduceIte, SymShrTokMatch.nil_iff] at htok
      subst htok; dsimp only [symRawShrTokBag]; iintro _; ipureintro; trivial
    · simp only [symShrLeaves, hhs, ↓reduceIte] at htok
      iintro H
      have H' : ([∗list] r ∈ rs, ProjResShrCore (GF := GF) allowAdt γt [r] shr (.refMut ρ τ_in) (.borrowMut ℓ v_in)) ⊢
          ([∗list] r ∈ rs, ProjResShrCore Bool.false γt [r] shr τ_in v_in) :=
        BI.BigSepL.bigSepL_mono (fun {_ _} _ => by rw [ProjResShrCore_refMut]; simp [hhs])
      ihave H'' := H' $$ H
      iapply (ih_own (Ty.hasBorrows_of_hasRef hhs) hlen hnd (fun r hr => hsub r (by simp [Ty.allRegions, hr])) htok) $$ H''
  | @pair τ₀ τ₁ v₀ v₁ hv₀ hv₁ hm₀ hm₁ ih₀ ih₁ =>
    intro htok
    simp only [symShrLeaves, symShrTokMatch_append_iff] at htok
    obtain ⟨shr₀, shr₁, rfl, htok₀, htok₁⟩ := htok
    have hsp : splitShrFor τ₀ v₀ (shr₀ ++ shr₁) = some (shr₀, shr₁) :=
      splitShrListFor_append_right (rem := shr₁) _ (SymShrTokMatch_splitShrFor_eq_some hm₀ htok₀)
    have hlen₀ : shr₀.length ≤ n := by simp at hlen; omega
    have hlen₁ : shr₁.length ≤ n := by simp at hlen; omega
    iintro H
    have hsplit : ([∗list] r ∈ rs, ProjResShrCore (GF := GF) allowAdt γt [r] (shr₀ ++ shr₁) (.pair τ₀ τ₁) (.pair v₀ v₁)) ⊢
        ([∗list] r ∈ rs, ProjResShrCore allowAdt γt [r] shr₀ τ₀ v₀) ∗
        ([∗list] r ∈ rs, ProjResShrCore allowAdt γt [r] shr₁ τ₁ v₁) := by
      refine (BI.BigSepL.bigSepL_mono (fun {_ _} _ => ?_)).trans BI.BigSepL.bigSepL_sep_eqv.1
      rw [ProjResShrCore_pair, hsp]
    icases hsplit $$ H with ⟨H₀, H₁⟩
    ihave Hb₀ := ih₀ hlen₀ hnd (fun ρ hρ => hsub ρ (by simp [Ty.allRegions, hρ])) htok₀ $$ H₀
    ihave Hb₁ := ih₁ hlen₁ hnd (fun ρ hρ => hsub ρ (by simp [Ty.allRegions, hρ])) htok₁ $$ H₁
    iapply (symRawShrTokBag_append γt shr₀ shr₁).mpr; iframe Hb₀ Hb₁
  | @left τ₀ τ₁ v τ₁_llbc _ hm₀ _ ih₀ =>
    intro htok; iintro H
    have H' : ([∗list] r ∈ rs, ProjResShrCore (GF := GF) allowAdt γt [r] shr (.sum τ₀ τ₁) (.left v τ₁_llbc)) ⊢
        ([∗list] r ∈ rs, ProjResShrCore allowAdt γt [r] shr τ₀ v) :=
      BI.BigSepL.bigSepL_mono (fun {_ _} _ => by rw [ProjResShrCore_sum_left])
    ihave H'' := H' $$ H
    iapply (ih₀ hlen hnd (fun ρ hρ => hsub ρ (by simp [Ty.allRegions, hρ])) (by simpa [symShrLeaves] using htok)) $$ H''
  | @right τ₀ τ₁ v τ₀_llbc _ hm₁ _ ih₁ =>
    intro htok; iintro H
    have H' : ([∗list] r ∈ rs, ProjResShrCore (GF := GF) allowAdt γt [r] shr (.sum τ₀ τ₁) (.right v τ₀_llbc)) ⊢
        ([∗list] r ∈ rs, ProjResShrCore allowAdt γt [r] shr τ₁ v) :=
      BI.BigSepL.bigSepL_mono (fun {_ _} _ => by rw [ProjResShrCore_sum_right])
    ihave H'' := H' $$ H
    iapply (ih₁ hlen hnd (fun ρ hρ => hsub ρ (by simp [Ty.allRegions, hρ])) (by simpa [symShrLeaves] using htok)) $$ H''

private theorem projResShr_distinctRegions_to_symRawShrTokBag {γt : LLBC.ThreadId}
    {τ : Ty} {v_llbc : LLBC.Val} {hv : DataVal} {shr : ShrList} {rs : List RegionVar}
    (hnd : rs.Nodup) (hsub : ∀ ρ ∈ τ.allRegions, ρ ∈ rs) (hmatch : SymTyMatchesOwn τ v_llbc hv)
    (htok : SymShrTokMatch shr (symShrLeaves τ v_llbc hv)) :
    ([∗list] r ∈ rs, ProjResShr (GF := GF) γt [r] shr τ v_llbc) ⊢ symRawShrTokBag γt shr :=
  (projResShrCore_distinctRegions_to_symRawShrTokBag_aux shr.length).1 (Nat.le_refl _) hnd hsub hmatch htok

private theorem symRawShrTokBag_to_shrTokBag {γt : LLBC.ThreadId} {L : Loan → LLBC.Loan} {S : ShrCtx} :
    ∀ {xs : List ShrOrigEntry}, (∀ p ∈ xs, L p.1 = p.2.1 ∧ S p.1 = some (p.2.2.2.1, p.2.2.2.2)) →
      symRawShrTokBag (GF := GF) γt (shrOfEntries xs) ⊢
        ∃ ls_out : List Loan, ⌜ls_out.Nodup ∧ ∀ ℓ, (fracOfEntries xs ℓ).isSome = Bool.true → ℓ ∈ ls_out⌝ ∗ shrTokBag γt L S (fracOfEntries xs) ls_out
  | [], _ => by
    iintro _; iexists []; isplit
    · ipureintro; exact ⟨List.nodup_nil, fun ℓ h => by simp [fracOfEntries, FracMap.empty] at h⟩
    · dsimp only [fracOfEntries, List.foldr_nil]; iapply shrTokBag_empty
  | (ℓ, ℓ_pl, q, u_pl, hv_s) :: rest, hxs => by
    obtain ⟨hL, hS⟩ := hxs (ℓ, ℓ_pl, q, u_pl, hv_s) List.mem_cons_self
    have hrest := symRawShrTokBag_to_shrTokBag (γt := γt) (L := L) (S := S) (xs := rest) (fun p hp => hxs p (List.mem_cons_of_mem _ hp))
    change symRawShrTokBag (GF := GF) γt ((ℓ_pl, q, u_pl) :: shrOfEntries rest) ⊢ _
    have hfe : fracOfEntries ((ℓ, ℓ_pl, q, u_pl, hv_s) :: rest) = FracMap.add (FracMap.single ℓ q.toShrFrac) (fracOfEntries rest) := rfl
    rw [hfe]; dsimp only [symRawShrTokBag]; iintro ⟨Hraw, Hbag⟩
    ihave Htok := (symRawShrTok_to_optShrTok γt L S ℓ ℓ_pl q u_pl hv_s hL hS) $$ Hraw
    icases hrest $$ Hbag with ⟨%ls, ⟨%hnd, %hcov⟩, Hls⟩
    let ls' := if ℓ ∈ ls then ls else ℓ :: ls
    have hnd' : ls'.Nodup := by by_cases hm : ℓ ∈ ls <;> simp [ls', hm, hnd]
    have hcov' : ∀ ℓ', (FracMap.add (FracMap.single ℓ q.toShrFrac) (fracOfEntries rest) ℓ').isSome = Bool.true → ℓ' ∈ ls' := by
      intro ℓ' hs; by_cases he : ℓ' = ℓ
      · subst he; by_cases hm : ℓ' ∈ ls <;> simp [ls', hm]
      · have hmem := hcov ℓ' (by simp only [FracMap.add, FracMap.single, beq_false_of_ne he] at hs; exact hs)
        by_cases hm : ℓ ∈ ls <;> simp [ls', hm, hmem]
    iexists ls'; isplit; · ipureintro; exact ⟨hnd', hcov'⟩
    · iapply (shrTokBag_deposit_single γt L S ℓ q.toShrFrac hnd hcov); iframe Htok Hls

private theorem nodup_fst_filterMap {α : Type} (f : RegionVar × DataVal → Option α)
    (g : α → RegionVar) (hg : ∀ p a, f p = some a → g a = p.1)
    {xs : List (RegionVar × DataVal)} (hnd : (xs.map Prod.fst).Nodup) :
    ((xs.filterMap f).map g).Nodup := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.map_cons, List.nodup_cons] at hnd
    simp only [List.filterMap_cons]
    cases hf : f x with
    | none => exact ih hnd.2
    | some a =>
      rw [List.map_cons, List.nodup_cons]
      refine ⟨fun hmem => hnd.1 ?_, ih hnd.2⟩
      obtain ⟨b, hb, hgb⟩ := List.mem_map.mp hmem
      obtain ⟨y, hy, hfy⟩ := List.mem_filterMap.mp hb
      have hxy : x.1 = y.1 := (hg x a hf).symm.trans (hgb.symm.trans (hg y b hfy))
      rw [hxy]
      exact List.mem_map_of_mem hy

private theorem projResMut_list_split_pair {γt : LLBC.ThreadId} {τ₀ τ₁ : Ty} {u₀ u₁ : LLBC.Val} :
    ∀ regVals : List (RegionVar × DataVal),
      ([∗list] p ∈ regVals, ProjResMut (GF := GF) γt [p.1] (.pair τ₀ τ₁) (.pair u₀ u₁) p.2) ⊢
        ⌜(∀ r dv, (r, dv) ∈ regVals → (giveBackDataTy? [r] τ₀).isSome = Bool.true →
            ∃ dv₀, (r, dv₀) ∈ regVals.filterMap fun (r, dv) => (splitRegGBsPair [r] τ₀ τ₁ dv).1.map (r, ·)) ∧
         (∀ r dv, (r, dv) ∈ regVals → (giveBackDataTy? [r] τ₁).isSome = Bool.true →
            ∃ dv₁, (r, dv₁) ∈ regVals.filterMap fun (r, dv) => (splitRegGBsPair [r] τ₀ τ₁ dv).2.map (r, ·))⌝ ∗
        ([∗list] p ∈ regVals.filterMap fun (r, dv) => (splitRegGBsPair [r] τ₀ τ₁ dv).1.map (r, ·), ProjResMut γt [p.1] τ₀ u₀ p.2) ∗
        ([∗list] p ∈ regVals.filterMap fun (r, dv) => (splitRegGBsPair [r] τ₀ τ₁ dv).2.map (r, ·), ProjResMut γt [p.1] τ₁ u₁ p.2)
  | [] => by
    iintro _; isplit; · ipureintro; exact ⟨by simp, by simp⟩
    · simp only [List.filterMap_nil]; isplitl [] <;> (iapply BI.BigSepL.bigSepL_nil.mpr; ipureintro; trivial)
  | (r, dv) :: rest => by
    have ih := projResMut_list_split_pair (γt := γt) (τ₀ := τ₀) (τ₁ := τ₁) (u₀ := u₀) (u₁ := u₁) rest
    dsimp only [List.filterMap_cons]; iintro H
    icases BI.BigSepL.bigSepL_cons.mp $$ H with ⟨Hhd, Htl⟩
    icases ih $$ Htl with ⟨⟨%hp₀, %hp₁⟩, Ht₀, Ht₁⟩; dsimp only [splitRegGBsPair]
    cases h0 : giveBackDataTy? [r] τ₀ <;> cases h1 : giveBackDataTy? [r] τ₁
    · simp only [Option.map_none]; isplit
      · ipureintro; refine ⟨fun _ _ hm hg => ?_, fun _ _ hm hg => ?_⟩ <;> rcases List.mem_cons.mp hm with he | ht
        · cases he; simp [h0] at hg
        · exact hp₀ _ _ ht hg
        · cases he; simp [h1] at hg
        · exact hp₁ _ _ ht hg
      · iframe Ht₀ Ht₁
    · simp only [Option.map_none, Option.map_some]
      have hhd₁ : ProjResMut (GF := GF) γt [r] (.pair τ₀ τ₁) (.pair u₀ u₁) dv ⊢ ProjResMut γt [r] τ₁ u₁ dv := by dsimp only [ProjResMut]; rw [h0, h1]
      ihave Hhd₁ := hhd₁ $$ Hhd; isplit
      · ipureintro; refine ⟨fun _ _ hm hg => ?_, fun _ _ hm hg => ?_⟩ <;> rcases List.mem_cons.mp hm with he | ht
        · cases he; simp [h0] at hg
        · exact hp₀ _ _ ht hg
        · cases he; exact ⟨dv, List.mem_cons_self⟩
        · exact (hp₁ _ _ ht hg).imp fun _ h => List.mem_cons_of_mem _ h
      · isplitl [Ht₀]; · iexact Ht₀
        · iapply BI.BigSepL.bigSepL_cons.mpr; iframe Hhd₁ Ht₁
    · simp only [Option.map_none, Option.map_some]
      have hhd₀ : ProjResMut (GF := GF) γt [r] (.pair τ₀ τ₁) (.pair u₀ u₁) dv ⊢ ProjResMut γt [r] τ₀ u₀ dv := by dsimp only [ProjResMut]; rw [h0, h1]
      ihave Hhd₀ := hhd₀ $$ Hhd; isplit
      · ipureintro; refine ⟨fun _ _ hm hg => ?_, fun _ _ hm hg => ?_⟩ <;> rcases List.mem_cons.mp hm with he | ht
        · cases he; exact ⟨dv, List.mem_cons_self⟩
        · exact (hp₀ _ _ ht hg).imp fun _ h => List.mem_cons_of_mem _ h
        · cases he; simp [h1] at hg
        · exact hp₁ _ _ ht hg
      · isplitr [Ht₁]; · iapply BI.BigSepL.bigSepL_cons.mpr; iframe Hhd₀ Ht₀
        · iexact Ht₁
    · cases dv with
      | pair dv₀ dv₁ =>
        simp only [Option.map_some]
        have hhd₂ : ProjResMut (GF := GF) γt [r] (.pair τ₀ τ₁) (.pair u₀ u₁) (.pair dv₀ dv₁) ⊢
            ProjResMut γt [r] τ₀ u₀ dv₀ ∗ ProjResMut γt [r] τ₁ u₁ dv₁ := by dsimp only [ProjResMut]; rw [h0, h1]
        icases hhd₂ $$ Hhd with ⟨H₀, H₁⟩; isplit
        · ipureintro; refine ⟨fun _ _ hm hg => ?_, fun _ _ hm hg => ?_⟩ <;> rcases List.mem_cons.mp hm with he | ht
          · cases he; exact ⟨dv₀, List.mem_cons_self⟩
          · exact (hp₀ _ _ ht hg).imp fun _ h => List.mem_cons_of_mem _ h
          · cases he; exact ⟨dv₁, List.mem_cons_self⟩
          · exact (hp₁ _ _ ht hg).imp fun _ h => List.mem_cons_of_mem _ h
        · isplitl [H₀ Ht₀] <;> (iapply BI.BigSepL.bigSepL_cons.mpr; first | iframe H₀ Ht₀ | iframe H₁ Ht₁)
      | lit _ | inl _ | inr _ | rawPtr _ _ | cellId _ | adt _ _ =>
        irevert Hhd; dsimp only [ProjResMut]; rw [h0, h1]; iintro %hf; cases hf

private theorem projResMut_list_split_left {γt : LLBC.ThreadId} {τ₀ τ₁ : Ty} {u₀ : LLBC.Val} {τ₁_llbc : LLBC.Ty} :
    ∀ regVals : List (RegionVar × DataVal),
      ([∗list] p ∈ regVals, ProjResMut (GF := GF) γt [p.1] (.sum τ₀ τ₁) (.left u₀ τ₁_llbc) p.2) ⊢
        ⌜∀ r dv, (r, dv) ∈ regVals → (giveBackDataTy? [r] τ₀).isSome = Bool.true →
            ∃ dv₀, (r, dv₀) ∈ regVals.filterMap fun (r, dv) => (splitRegGBsLeft [r] τ₀ τ₁ dv).map (r, ·)⌝ ∗
        ([∗list] p ∈ regVals.filterMap fun (r, dv) => (splitRegGBsLeft [r] τ₀ τ₁ dv).map (r, ·), ProjResMut γt [p.1] τ₀ u₀ p.2)
  | [] => by
    iintro _; isplit
    · ipureintro; exact by simp
    · simp only [List.filterMap_nil]; iapply BI.BigSepL.bigSepL_nil.mpr; ipureintro; trivial
  | (r, dv) :: rest => by
    have ih := projResMut_list_split_left (γt := γt) (τ₀ := τ₀) (τ₁ := τ₁) (u₀ := u₀) (τ₁_llbc := τ₁_llbc) rest
    dsimp only [List.filterMap_cons]; iintro H
    icases BI.BigSepL.bigSepL_cons.mp $$ H with ⟨Hhd, Htl⟩
    icases ih $$ Htl with ⟨%hp, Ht₀⟩; dsimp only [splitRegGBsLeft]
    cases hg : giveBackDataTy? [r] (.sum τ₀ τ₁) with
    | none =>
      have hg₀ : giveBackDataTy? [r] τ₀ = none := by
        dsimp only [giveBackDataTy?] at hg; cases h0 : giveBackDataTy? [r] τ₀ <;> cases h1 : giveBackDataTy? [r] τ₁ <;> simp [h0, h1] at hg ⊢
      rw [hg₀]; simp only [Option.map_none]; isplit
      · ipureintro; intro _ _ hm hg'; rcases List.mem_cons.mp hm with he | ht
        · cases he; simp [hg₀] at hg'
        · exact hp _ _ ht hg'
      · iexact Ht₀
    | some _ =>
      cases dv with
      | inl dv₀ =>
        cases h0 : giveBackDataTy? [r] τ₀ with
        | none =>
          simp only [Option.map_none]; isplit
          · ipureintro; intro _ _ hm hg'; rcases List.mem_cons.mp hm with he | ht
            · cases he; simp [h0] at hg'
            · exact hp _ _ ht hg'
          · iexact Ht₀
        | some _ =>
          simp only [Option.map_some]
          have hhd₀ : ProjResMut (GF := GF) γt [r] (.sum τ₀ τ₁) (.left u₀ τ₁_llbc) (.inl dv₀) ⊢ ProjResMut γt [r] τ₀ u₀ dv₀ := by dsimp only [ProjResMut]; rw [hg]
          ihave Hhd₀ := hhd₀ $$ Hhd; isplit
          · ipureintro; intro _ _ hm hg'; rcases List.mem_cons.mp hm with he | ht
            · cases he; exact ⟨dv₀, List.mem_cons_self⟩
            · exact (hp _ _ ht hg').imp fun _ h => List.mem_cons_of_mem _ h
          · iapply BI.BigSepL.bigSepL_cons.mpr; iframe Hhd₀ Ht₀
      | lit _ | inr _ | rawPtr _ _ | cellId _ | adt _ _ | pair _ _ =>
        irevert Hhd; dsimp only [ProjResMut]; rw [hg]; iintro %hf; cases hf

private theorem projResMut_list_split_right {γt : LLBC.ThreadId} {τ₀ τ₁ : Ty} {u₁ : LLBC.Val} {τ₀_llbc : LLBC.Ty} :
    ∀ regVals : List (RegionVar × DataVal),
      ([∗list] p ∈ regVals, ProjResMut (GF := GF) γt [p.1] (.sum τ₀ τ₁) (.right u₁ τ₀_llbc) p.2) ⊢
        ⌜∀ r dv, (r, dv) ∈ regVals → (giveBackDataTy? [r] τ₁).isSome = Bool.true →
            ∃ dv₁, (r, dv₁) ∈ regVals.filterMap fun (r, dv) => (splitRegGBsRight [r] τ₀ τ₁ dv).map (r, ·)⌝ ∗
        ([∗list] p ∈ regVals.filterMap fun (r, dv) => (splitRegGBsRight [r] τ₀ τ₁ dv).map (r, ·), ProjResMut γt [p.1] τ₁ u₁ p.2)
  | [] => by
    iintro _; isplit
    · ipureintro; exact by simp
    · simp only [List.filterMap_nil]; iapply BI.BigSepL.bigSepL_nil.mpr; ipureintro; trivial
  | (r, dv) :: rest => by
    have ih := projResMut_list_split_right (γt := γt) (τ₀ := τ₀) (τ₁ := τ₁) (u₁ := u₁) (τ₀_llbc := τ₀_llbc) rest
    dsimp only [List.filterMap_cons]; iintro H
    icases BI.BigSepL.bigSepL_cons.mp $$ H with ⟨Hhd, Htl⟩
    icases ih $$ Htl with ⟨%hp, Ht₁⟩; dsimp only [splitRegGBsRight]
    cases hg : giveBackDataTy? [r] (.sum τ₀ τ₁) with
    | none =>
      have hg₁ : giveBackDataTy? [r] τ₁ = none := by
        dsimp only [giveBackDataTy?] at hg; cases h0 : giveBackDataTy? [r] τ₀ <;> cases h1 : giveBackDataTy? [r] τ₁ <;> simp [h0, h1] at hg ⊢
      rw [hg₁]; simp only [Option.map_none]; isplit
      · ipureintro; intro _ _ hm hg'; rcases List.mem_cons.mp hm with he | ht
        · cases he; simp [hg₁] at hg'
        · exact hp _ _ ht hg'
      · iexact Ht₁
    | some _ =>
      cases dv with
      | inr dv₁ =>
        cases h1 : giveBackDataTy? [r] τ₁ with
        | none =>
          simp only [Option.map_none]; isplit
          · ipureintro; intro _ _ hm hg'; rcases List.mem_cons.mp hm with he | ht
            · cases he; simp [h1] at hg'
            · exact hp _ _ ht hg'
          · iexact Ht₁
        | some _ =>
          simp only [Option.map_some]
          have hhd₁ : ProjResMut (GF := GF) γt [r] (.sum τ₀ τ₁) (.right u₁ τ₀_llbc) (.inr dv₁) ⊢ ProjResMut γt [r] τ₁ u₁ dv₁ := by dsimp only [ProjResMut]; rw [hg]
          ihave Hhd₁ := hhd₁ $$ Hhd; isplit
          · ipureintro; intro _ _ hm hg'; rcases List.mem_cons.mp hm with he | ht
            · cases he; exact ⟨dv₁, List.mem_cons_self⟩
            · exact (hp _ _ ht hg').imp fun _ h => List.mem_cons_of_mem _ h
          · iapply BI.BigSepL.bigSepL_cons.mpr; iframe Hhd₁ Ht₁
      | lit _ | inl _ | rawPtr _ _ | cellId _ | adt _ _ | pair _ _ =>
        irevert Hhd; dsimp only [ProjResMut]; rw [hg]; iintro %hf; cases hf

private theorem projSymBRegVal?_eq_some_of_mem {r : RegionVar} {dv : DataVal} :
    ∀ {xs : List (RegionVar × DataVal)},
      (xs.map Prod.fst).Nodup → (r, dv) ∈ xs → projSymBRegVal? xs r = some dv
  | [], _, h => nomatch h
  | (r', dv') :: rest, hnd, hm => by
    rw [List.map_cons, List.nodup_cons] at hnd
    dsimp only [projSymBRegVal?]
    rcases List.mem_cons.mp hm with he | ht
    · cases he; simp
    · have hne : r' ≠ r := fun he => hnd.1 (he ▸ List.mem_map.mpr ⟨_, ht, rfl⟩)
      dsimp only [projSymBRegVal?, List.find?]; rw [beq_false_of_ne hne]
      exact projSymBRegVal?_eq_some_of_mem hnd.2 ht

private theorem absMutBorrowOutputs_append {γt : LLBC.ThreadId} {L : Loan → LLBC.Loan} :
    ∀ {s₀ s₁ : List (Loan × Ty)} {h₀ h₁ : List DataVal},
      s₀.length = h₀.length →
      (absMutBorrowOutputs (GF := GF) γt L s₀ h₀ ∗ absMutBorrowOutputs γt L s₁ h₁) ⊢
        absMutBorrowOutputs γt L (s₀ ++ s₁) (h₀ ++ h₁)
  | [], _, [], h₁, _ => by
    dsimp only [absMutBorrowOutputs]; rw [List.nil_append, List.nil_append]
    iintro ⟨_, H⟩; iexact H
  | _ :: _, _, [], _, hlen => by cases hlen
  | [], _, _ :: _, _, hlen => by cases hlen
  | (ℓ, τ) :: s₀, s₁, hv :: h₀, h₁, hlen => by
    dsimp only [absMutBorrowOutputs, List.cons_append]
    iintro ⟨⟨Hhd, Htl⟩, H₁⟩
    isplitl [Hhd]; · iexact Hhd
    · iapply (absMutBorrowOutputs_append (Nat.succ.inj hlen)); iframe Htl H₁

private theorem projResMut_collectHelperOutTable {γt : LLBC.ThreadId} {L : Loan → LLBC.Loan} :
    ∀ {v : Val} {τ : Ty} {u_llbc : LLBC.Val} {hu : DataVal} (regVals : List (RegionVar × DataVal)),
      v.canMove = Bool.true → v.mutBorrowPayloadsPlain = Bool.true →
      EqUpToRegions v.ty τ → τ.flatMut = Bool.true → τ.noRawPtrRegions = Bool.true →
      SymTyMatchesOwn τ u_llbc hu → borrowMutLLBCMatch L v u_llbc →
      (regVals.map Prod.fst).Nodup →
      (∀ r ∈ τ.allRegions, (giveBackDataTy? [r] τ).isSome = Bool.true → ∃ dv, (r, dv) ∈ regVals) →
      ([∗list] p ∈ regVals, ProjResMut (GF := GF) γt [p.1] τ u_llbc p.2) ⊢
        ∃ outTable : List ((SlotKey × DataTy) × DataVal),
          ⌜collectHelperOutTable regVals v τ = some outTable ∧
           outTable.map Prod.fst = v.activeBorrowsMutData.map (fun (ℓ, dty) => (.loan ℓ, dty)) ∧
           (activeBorrowMutTys v).length = outTable.length⌝ ∗
          absMutBorrowOutputs γt L (activeBorrowMutTys v) (outTable.map Prod.snd) := by
  intro v; induction v with
  | lit _ | rawPtr _ _ _ | sym _ _ | borrowShr _ _ | symB _ _ =>
    intro τ _ _ _ _ _ _ _ _ _ _ _ _; iintro _; iexists []
    isplit; · ipureintro; refine ⟨by cases τ <;> simp [collectHelperOutTable], rfl, rfl⟩
    · simp only [activeBorrowMutTys, List.map_nil, absMutBorrowOutputs]; ipureintro; trivial
  | bot _ | loanMut _ _ | loanShr _ _ | borrowRes _ _ | ignored _ =>
    intro _ _ _ _ hm; simp [Val.canMove, Val.canTakeMutBor] at hm
  | left w τ₁_w ih =>
    intro τ _ _ regVals hm hmp heq hflat hnr hmatch hbm hnd hsub
    cases heq with | @sum _ _ τ₀_t τ₁_t heq₀ _ => cases hmatch with
    | @left _ _ u₀ τ₁_llbc _ hm₀ _ =>
      simp only [Ty.flatMut, Ty.noRawPtrRegions, Bool.and_eq_true] at hflat hnr
      let regVals₀ := regVals.filterMap fun (r, dv) => (splitRegGBsLeft [r] τ₀_t τ₁_t dv).map (r, ·)
      have hnd₀ : (regVals₀.map Prod.fst).Nodup := nodup_fst_filterMap _ Prod.fst (fun _ a h => by simp only [Option.map_eq_some_iff] at h; obtain ⟨_, _, rfl⟩ := h; rfl) hnd
      iintro H; icases projResMut_list_split_left regVals $$ H with ⟨%hp₀, H₀⟩
      have hsub₀ : ∀ r ∈ τ₀_t.allRegions, (giveBackDataTy? [r] τ₀_t).isSome = Bool.true → ∃ dv₀, (r, dv₀) ∈ regVals₀ := fun r hr hg => by
        obtain ⟨dv, hmem⟩ := hsub r (by simp [Ty.allRegions, hr]) (by cases h0 : giveBackDataTy? [r] τ₀_t <;> simp [h0] at hg; simp [giveBackDataTy?, h0])
        exact hp₀ r dv hmem hg
      icases ih regVals₀ hm hmp heq₀ hflat.1 hnr.1 hm₀ hbm hnd₀ hsub₀ $$ H₀ with ⟨%out₀, ⟨%hcol₀, %hk₀, %hlen₀⟩, Hout₀⟩
      iexists out₀; isplit; · ipureintro; exact ⟨hcol₀, hk₀, hlen₀⟩
      · dsimp only [activeBorrowMutTys]; iexact Hout₀
    | right _ _ => simp [borrowMutLLBCMatch] at hbm
  | right w τ₀_w ih =>
    intro τ _ _ regVals hm hmp heq hflat hnr hmatch hbm hnd hsub
    cases heq with | @sum _ _ τ₀_t τ₁_t _ heq₁ => cases hmatch with
    | @right _ _ u₁ τ₀_llbc _ hm₁ _ =>
      simp only [Ty.flatMut, Ty.noRawPtrRegions, Bool.and_eq_true] at hflat hnr
      let regVals₁ := regVals.filterMap fun (r, dv) => (splitRegGBsRight [r] τ₀_t τ₁_t dv).map (r, ·)
      have hnd₁ : (regVals₁.map Prod.fst).Nodup := nodup_fst_filterMap _ Prod.fst (fun _ a h => by simp only [Option.map_eq_some_iff] at h; obtain ⟨_, _, rfl⟩ := h; rfl) hnd
      iintro H; icases projResMut_list_split_right regVals $$ H with ⟨%hp₁, H₁⟩
      have hsub₁ : ∀ r ∈ τ₁_t.allRegions, (giveBackDataTy? [r] τ₁_t).isSome = Bool.true → ∃ dv₁, (r, dv₁) ∈ regVals₁ := fun r hr hg => by
        obtain ⟨dv, hmem⟩ := hsub r (by simp [Ty.allRegions, hr]) (by cases h1 : giveBackDataTy? [r] τ₁_t <;> simp [h1] at hg; cases h0 : giveBackDataTy? [r] τ₀_t <;> simp [giveBackDataTy?, h0, h1])
        exact hp₁ r dv hmem hg
      icases ih regVals₁ hm hmp heq₁ hflat.2 hnr.2 hm₁ hbm hnd₁ hsub₁ $$ H₁ with ⟨%out₁, ⟨%hcol₁, %hk₁, %hlen₁⟩, Hout₁⟩
      iexists out₁; isplit; · ipureintro; exact ⟨hcol₁, hk₁, hlen₁⟩
      · dsimp only [activeBorrowMutTys]; iexact Hout₁
    | left _ _ => simp [borrowMutLLBCMatch] at hbm
  | pair v₀ v₁ ih₀ ih₁ =>
    intro τ _ _ regVals hm hmp heq hflat hnr hmatch hbm hnd hsub
    cases heq with | @pair _ _ τ₀_t τ₁_t heq₀ heq₁ => cases hmatch with | @pair _ _ u₀ u₁ hv₀ hv₁ hm₀ hm₁ =>
    simp only [Val.canMove, Val.canTakeMutBor, Val.mutBorrowPayloadsPlain, Ty.flatMut, Ty.noRawPtrRegions, Bool.and_eq_true] at hm hmp hflat hnr
    let regVals₀ := regVals.filterMap fun (r, dv) => (splitRegGBsPair [r] τ₀_t τ₁_t dv).1.map (r, ·)
    let regVals₁ := regVals.filterMap fun (r, dv) => (splitRegGBsPair [r] τ₀_t τ₁_t dv).2.map (r, ·)
    have hnd₀ : (regVals₀.map Prod.fst).Nodup := nodup_fst_filterMap _ Prod.fst (fun _ a h => by simp only [Option.map_eq_some_iff] at h; obtain ⟨_, _, rfl⟩ := h; rfl) hnd
    have hnd₁ : (regVals₁.map Prod.fst).Nodup := nodup_fst_filterMap _ Prod.fst (fun _ a h => by simp only [Option.map_eq_some_iff] at h; obtain ⟨_, _, rfl⟩ := h; rfl) hnd
    iintro H; icases projResMut_list_split_pair regVals $$ H with ⟨⟨%hp₀, %hp₁⟩, H₀, H₁⟩
    have hsub₀ : ∀ r ∈ τ₀_t.allRegions, (giveBackDataTy? [r] τ₀_t).isSome = Bool.true → ∃ dv₀, (r, dv₀) ∈ regVals₀ := fun r hr hg => by
      obtain ⟨dv, hmem⟩ := hsub r (by simp [Ty.allRegions, hr]) (by cases h0 : giveBackDataTy? [r] τ₀_t <;> cases h1 : giveBackDataTy? [r] τ₁_t <;> simp [giveBackDataTy?, combinePairBackTy, h0, h1] at hg ⊢)
      exact hp₀ r dv hmem hg
    have hsub₁ : ∀ r ∈ τ₁_t.allRegions, (giveBackDataTy? [r] τ₁_t).isSome = Bool.true → ∃ dv₁, (r, dv₁) ∈ regVals₁ := fun r hr hg => by
      obtain ⟨dv, hmem⟩ := hsub r (by simp [Ty.allRegions, hr]) (by cases h0 : giveBackDataTy? [r] τ₀_t <;> cases h1 : giveBackDataTy? [r] τ₁_t <;> simp [giveBackDataTy?, combinePairBackTy, h0, h1] at hg ⊢)
      exact hp₁ r dv hmem hg
    icases ih₀ regVals₀ hm.1 hmp.1 heq₀ hflat.1 hnr.1 hm₀ hbm.1 hnd₀ hsub₀ $$ H₀ with ⟨%out₀, ⟨%hcol₀, %hk₀, %hlen₀⟩, Hout₀⟩
    icases ih₁ regVals₁ hm.2 hmp.2 heq₁ hflat.2 hnr.2 hm₁ hbm.2 hnd₁ hsub₁ $$ H₁ with ⟨%out₁, ⟨%hcol₁, %hk₁, %hlen₁⟩, Hout₁⟩
    iexists (out₀ ++ out₁); isplit
    · ipureintro; refine ⟨by dsimp only [collectHelperOutTable]; rw [hcol₀, hcol₁],
        by simp only [List.map_append, Val.activeBorrowsMutData, hk₀, hk₁], by simp only [activeBorrowMutTys, List.length_append, hlen₀, hlen₁]⟩
    · simp only [activeBorrowMutTys, List.map_append]; iapply (absMutBorrowOutputs_append (by rw [hlen₀, List.length_map])); iframe Hout₀ Hout₁
  | borrowMut ℓ w =>
    intro τ _ _ regVals _ _ heq hflat hnr hmatch hbm hnd hsub
    cases heq with | @refMut _ r _ τ_b heq_b => cases hmatch with | @refMut _ _ v_out_llbc _ _ _ _ _ _ _ _ =>
    simp only [borrowMutLLBCMatch] at hbm; simp only [Ty.flatMut, Bool.not_eq_true'] at hflat
    have hw_eq := eq_of_eqUpToRegions_of_hasBorrows_false ((eqUpToRegions_hasBorrows heq_b).trans hflat) ((eqUpToRegions_noRawPtrRegions heq_b).trans hnr) heq_b
    obtain ⟨gb, hmem⟩ := hsub r (by simp [Ty.allRegions]) (by simp [giveBackDataTy?])
    iintro H; icases bigSepL_extract_mem (List.Pairwise.of_map Prod.fst (fun {_ _} h he => h (congrArg _ he)) hnd) hmem $$ H with ⟨Hhd, _⟩
    icases (ProjResMut.expandSymRefMut (r := r) (R := [r]) (by simp) hflat).mp $$ Hhd with ⟨%v_out_llbc', %⟨_, hplain⟩, Hpt⟩
    dsimp only at hplain; rw [← hw_eq] at hplain
    iexists [((.loan ℓ, eraseTyData w.ty), gb)]; isplit
    · ipureintro; exact ⟨by simp [collectHelperOutTable, projSymBRegVal?_eq_some_of_mem hnd hmem], rfl, rfl⟩
    · simp only [activeBorrowMutTys, List.map_cons, List.map_nil, absMutBorrowOutputs]
      isplitl [Hpt]; · rw [hbm]; iexists v_out_llbc'; iframe Hpt; ipureintro; exact hplain
      · ipureintro; trivial

private theorem val_containsBorrowShrRes_of_lookup :
    ∀ {v_r v : Val} {vh : ValHole} {ℓ : Loan}, v_r.lookup vh = some v → v.containsBorrowShrRes ℓ = Bool.true → v_r.containsBorrowShrRes ℓ = Bool.true := by
  intro v_r; induction v_r with
  | pair a b iha ihb =>
    intro _ vh _ hl hc; rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, _, rfl⟩
    · cases hl; exact hc
    · rw [Val.lookup_prepend] at hl; cases δ₀ <;> simp only [Val.lookup] at hl <;> try contradiction
      · simp [Val.containsBorrowShrRes, iha hl hc]
      · simp [Val.containsBorrowShrRes, ihb hl hc]
  | left a _ ih | right a _ ih | borrowMut _ a ih | loanShr _ a ih =>
    intro _ vh _ hl hc; rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, _, rfl⟩
    · cases hl; exact hc
    · rw [Val.lookup_prepend] at hl; cases δ₀ <;> simp only [Val.lookup] at hl <;> first | contradiction | exact ih hl hc
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | symB _ _ | ignored _ =>
    intro _ vh _ hl hc; rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, _, rfl⟩
    · cases hl; exact hc
    · rw [Val.lookup_prepend] at hl; cases δ₀ <;> cases hl

private theorem countBorrowMut_le_of_lookup :
    ∀ {v_r v : Val} {vh : ValHole} {ℓ : Loan}, v_r.lookup vh = some v → v.countBorrowMut ℓ ≤ v_r.countBorrowMut ℓ := by
  intro v_r; induction v_r with
  | pair a b iha ihb =>
    intro _ vh ℓ hl; rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, _, rfl⟩
    · cases hl; exact Nat.le_refl _
    · rw [Val.lookup_prepend] at hl; cases δ₀ <;> simp only [Val.lookup] at hl <;> try contradiction
      · exact Nat.le_trans (iha hl) (by simp only [Val.countBorrowMut]; omega)
      · exact Nat.le_trans (ihb hl) (by simp only [Val.countBorrowMut]; omega)
  | left a _ ih | right a _ ih | loanShr _ a ih =>
    intro _ vh _ hl; rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, _, rfl⟩
    · cases hl; exact Nat.le_refl _
    · rw [Val.lookup_prepend] at hl; cases δ₀ <;> simp only [Val.lookup] at hl <;> first | contradiction | exact ih hl
  | borrowMut ℓ' a ih =>
    intro _ vh ℓ hl; rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, _, rfl⟩
    · cases hl; exact Nat.le_refl _
    · rw [Val.lookup_prepend] at hl; cases δ₀ <;> simp only [Val.lookup] at hl <;> try contradiction
      exact Nat.le_trans (ih hl) (by simp only [Val.countBorrowMut]; omega)
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | symB _ _ | ignored _ =>
    intro _ vh _ hl; rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, _, rfl⟩
    · cases hl; exact Nat.le_refl _
    · rw [Val.lookup_prepend] at hl; cases δ₀ <;> cases hl

private theorem countBorrowMut_pos_of_mem_activeBorrowsMutData :
    ∀ {v : Val} {ℓ : Loan}, ℓ ∈ v.activeBorrowsMutData.map Prod.fst → 0 < v.countBorrowMut ℓ := by
  intro v; induction v with
  | pair a b iha ihb =>
    intro ℓ hm; simp only [Val.activeBorrowsMutData, List.map_append, List.mem_append, Val.countBorrowMut] at hm ⊢
    rcases hm with h | h <;> first | (have := iha h; omega) | (have := ihb h; omega)
  | left _ _ ih | right _ _ ih | loanShr _ _ ih => intro _ hm; exact ih hm
  | borrowMut _ _ => intro _ hm; simp only [Val.activeBorrowsMutData, List.map_cons, List.map_nil, List.mem_singleton] at hm; subst hm; simp only [Val.countBorrowMut, beq_self_eq_true, ↓reduceIte]; omega
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | symB _ _ | ignored _ => intro _ hm; simp [Val.activeBorrowsMutData] at hm

private theorem activeBorrowsMutData_nodup_of_countBorrowMut_le_one :
    ∀ {v : Val}, (∀ ℓ, v.countBorrowMut ℓ ≤ 1) → (v.activeBorrowsMutData.map Prod.fst).Nodup := by
  intro v; induction v with
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | symB _ _ | ignored _ => intro _; exact List.nodup_nil
  | left _ _ ih | right _ _ ih | loanShr _ _ ih => intro hc; exact ih hc
  | borrowMut _ _ => intro _; simp [Val.activeBorrowsMutData]
  | pair a b iha ihb =>
    intro hc; simp only [Val.activeBorrowsMutData, List.map_append, List.nodup_append]
    refine ⟨iha (fun ℓ => by have := hc ℓ; simp only [Val.countBorrowMut] at this; omega),
      ihb (fun ℓ => by have := hc ℓ; simp only [Val.countBorrowMut] at this; omega), fun ℓ₁ ha ℓ₂ hb heq => ?_⟩
    subst heq; have := countBorrowMut_pos_of_mem_activeBorrowsMutData ha; have := countBorrowMut_pos_of_mem_activeBorrowsMutData hb
    have hle := hc ℓ₁; simp only [Val.countBorrowMut] at hle; omega

private theorem valAllSymBs_eq_nil_of_hasNoSymB : ∀ {v : Val}, v.hasNoSymB = Bool.true → valAllSymBs v = [] := by
  intro v; induction v with
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | ignored _ => intro _; rfl
  | symB _ _ => intro h; simp [Val.hasNoSymB] at h
  | left _ _ ih | right _ _ ih | borrowMut _ _ ih | loanShr _ _ ih => intro h; exact ih h
  | pair _ _ iha ihb => intro h; simp only [Val.hasNoSymB, Bool.and_eq_true] at h; simp [valAllSymBs, iha h.1, ihb h.2]

private theorem valAllSymBs_update_borrowMut_symB :
    ∀ {v_r v v_r' : Val} {vh : ValHole} {ℓ_pp : Loan} {σ : SymId} {τ : Ty},
      v_r.lookup vh = some v → v.hasNoSymB = Bool.true → v_r.update vh (.borrowMut ℓ_pp (.symB σ τ)) = some v_r' →
      (valAllSymBs v_r').Perm (σ :: valAllSymBs v_r) := by
  intro v_r; induction v_r with
  | pair a b iha ihb =>
    intro _ v_r' vh _ _ _ hl hn hu; rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, _, rfl⟩
    · simp only [Val.lookup, Option.some.injEq] at hl; simp only [Val.update, Option.some.injEq] at hu; subst hl hu; rw [valAllSymBs_eq_nil_of_hasNoSymB hn]; rfl
    · rw [Val.lookup_prepend] at hl; rw [Val.update_prepend] at hu; cases δ₀ <;> simp only [Val.lookup, Option.map_eq_some_iff] at hl hu <;> try (cases hl; done)
      · obtain ⟨_, ha', rfl⟩ := hu; exact (iha hl hn ha').append_right (valAllSymBs b)
      · obtain ⟨_, hb', rfl⟩ := hu; exact ((ihb hl hn hb').append_left (valAllSymBs a)).trans List.perm_middle
  | left _ _ ih | right _ _ ih | borrowMut _ _ ih | loanShr _ _ ih =>
    intro _ _ vh _ _ _ hl hn hu; rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, _, rfl⟩
    · simp only [Val.lookup, Option.some.injEq] at hl; simp only [Val.update, Option.some.injEq] at hu; subst hl hu; rw [valAllSymBs_eq_nil_of_hasNoSymB hn]; rfl
    · rw [Val.lookup_prepend] at hl; rw [Val.update_prepend] at hu; cases δ₀ <;> simp only [Val.lookup, Option.map_eq_some_iff] at hl hu <;> try (cases hl; done)
      obtain ⟨_, ha', rfl⟩ := hu; simpa [valAllSymBs] using ih hl hn ha'
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | symB _ _ | ignored _ =>
    intro _ _ vh _ _ _ hl hn hu; rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, _, rfl⟩
    · simp only [Val.lookup, Option.some.injEq] at hl; simp only [Val.update, Option.some.injEq] at hu; subst hl hu; rw [valAllSymBs_eq_nil_of_hasNoSymB hn]; rfl
    · rw [Val.lookup_prepend] at hl; cases δ₀ <;> cases hl

private theorem hasNoLoans_of_canMove : ∀ {v : Val}, v.canMove = Bool.true →
    (∀ ℓ, v.containsLoanShr ℓ = Bool.false) ∧ (∀ ℓ, v.containsLoanMut ℓ = Bool.false) ∧ (∀ ℓ, v.findSharedLoan? ℓ = none) := by
  intro v hm; induction v with
  | lit _ | rawPtr _ _ _ | borrowShr _ _ | sym _ _ | symB _ _ => exact ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
  | bot _ | loanMut _ _ | loanShr _ _ | borrowRes _ _ | ignored _ => simp [Val.canMove, Val.canTakeMutBor] at hm
  | left _ _ ih | right _ _ ih | borrowMut _ _ ih => exact ih hm
  | pair _ _ ih₀ ih₁ =>
    simp only [Val.canMove, Val.canTakeMutBor, Bool.and_eq_true] at hm; obtain ⟨a1, a2, a3⟩ := ih₀ hm.1; obtain ⟨b1, b2, b3⟩ := ih₁ hm.2
    exact ⟨fun ℓ => by simp [Val.containsLoanShr, a1 ℓ, b1 ℓ], fun ℓ => by simp [Val.containsLoanMut, a2 ℓ, b2 ℓ], fun ℓ => by simp [Val.findSharedLoan?, a3 ℓ, b3 ℓ]⟩

private theorem valHole_insideSharedValue_prepend (δ : ValStep) (vh : ValHole) :
    (Hole.ValHole.prepend δ vh).insideSharedValue = (δ.isShared || vh.insideSharedValue) := by
  induction vh with | here => cases δ <;> rfl | step _ _ ih => dsimp only [Hole.ValHole.prepend, ValHole.insideSharedValue]; rw [ih, Bool.or_left_comm]

private theorem val_update_borrowMut_symB_props :
    ∀ {v_r v v_r' : Val} {vh : ValHole} {ℓ_pp : Loan} {σ : SymId} {τ : Ty},
      vh.insideSharedValue = Bool.false → v_r.lookup vh = some (.borrowMut ℓ₀ v) → v.canMove = Bool.true →
      v_r.update vh (.borrowMut ℓ_pp (.symB σ τ)) = some v_r' →
      (∀ ℓ, v_r'.containsLoanShr ℓ = v_r.containsLoanShr ℓ) ∧ (∀ ℓ, v_r'.containsLoanMut ℓ = v_r.containsLoanMut ℓ) ∧
      (∀ ℓ, v_r'.findSharedLoan? ℓ = v_r.findSharedLoan? ℓ) ∧ (∀ ℓ, v_r'.containsBorrowShrRes ℓ = Bool.true → v_r.containsBorrowShrRes ℓ = Bool.true) ∧
      (∀ ℓ, v_r'.containsLoan ℓ = Bool.true → v_r.containsLoan ℓ = Bool.true ∨ ℓ = ℓ_pp) := by
  intro v_r; induction v_r with
  | pair a b iha ihb =>
    intro _ _ vh _ _ _ hns hl hm hu; rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · cases hl
    · rw [Val.lookup_prepend] at hl; rw [Val.update_prepend] at hu
      have hns' : vh'.insideSharedValue = Bool.false := by rw [valHole_insideSharedValue_prepend, Bool.or_eq_false_iff] at hns; exact hns.2
      cases δ₀ <;> simp only [Val.lookup, Option.map_eq_some_iff] at hl hu <;> try (cases hl; done)
      · obtain ⟨_, ha', rfl⟩ := hu; obtain ⟨p1, p2, p3, p4, p5⟩ := iha hns' hl hm ha'
        exact ⟨fun ℓ => by simp [Val.containsLoanShr, p1 ℓ], fun ℓ => by simp [Val.containsLoanMut, p2 ℓ], fun ℓ => by simp [Val.findSharedLoan?, p3 ℓ],
          fun ℓ hb => by simp only [Val.containsBorrowShrRes, Bool.or_eq_true] at hb ⊢; exact hb.imp_left (p4 ℓ),
          fun ℓ hc => by simp only [Val.containsLoan, Bool.or_eq_true] at hc ⊢; exact hc.elim (fun h => (p5 ℓ h).imp_left Or.inl) (fun h => .inl (.inr h))⟩
      · obtain ⟨_, hb', rfl⟩ := hu; obtain ⟨p1, p2, p3, p4, p5⟩ := ihb hns' hl hm hb'
        exact ⟨fun ℓ => by simp [Val.containsLoanShr, p1 ℓ], fun ℓ => by simp [Val.containsLoanMut, p2 ℓ], fun ℓ => by simp [Val.findSharedLoan?, p3 ℓ],
          fun ℓ hb => by simp only [Val.containsBorrowShrRes, Bool.or_eq_true] at hb ⊢; exact hb.imp_right (p4 ℓ),
          fun ℓ hc => by simp only [Val.containsLoan, Bool.or_eq_true] at hc ⊢; exact hc.elim (fun h => .inl (.inl h)) (fun h => (p5 ℓ h).imp_left Or.inr)⟩
  | left _ _ ih | right _ _ ih =>
    intro _ _ vh _ _ _ hns hl hm hu; rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · cases hl
    · rw [Val.lookup_prepend] at hl; rw [Val.update_prepend] at hu
      have hns' : vh'.insideSharedValue = Bool.false := by rw [valHole_insideSharedValue_prepend, Bool.or_eq_false_iff] at hns; exact hns.2
      cases δ₀ <;> simp only [Val.lookup, Option.map_eq_some_iff] at hl hu <;> try (cases hl; done)
      obtain ⟨_, ha', rfl⟩ := hu; obtain ⟨p1, p2, p3, p4, p5⟩ := ih hns' hl hm ha'; exact ⟨p1, p2, p3, p4, p5⟩
  | borrowMut _ _ ih =>
    intro _ _ vh _ _ _ hns hl hm hu; rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp only [Val.lookup, Option.some.injEq] at hl; simp only [Val.update, Option.some.injEq] at hu
      cases hl; subst hu; obtain ⟨h1, h2, h3⟩ := hasNoLoans_of_canMove hm
      exact ⟨fun ℓ => by simp [Val.containsLoanShr, h1 ℓ], fun ℓ => by simp [Val.containsLoanMut, h2 ℓ], fun ℓ => by simp [Val.findSharedLoan?, h3 ℓ],
        fun _ hb => by simp [Val.containsBorrowShrRes] at hb, fun ℓ hc => by simp [Val.containsLoan] at hc; right; exact hc⟩
    · rw [Val.lookup_prepend] at hl; rw [Val.update_prepend] at hu
      have hns' : vh'.insideSharedValue = Bool.false := by rw [valHole_insideSharedValue_prepend, Bool.or_eq_false_iff] at hns; exact hns.2
      cases δ₀ <;> simp only [Val.lookup, Option.map_eq_some_iff] at hl hu <;> try (cases hl; done)
      obtain ⟨_, ha', rfl⟩ := hu; obtain ⟨p1, p2, p3, p4, p5⟩ := ih hns' hl hm ha'
      exact ⟨p1, p2, p3, p4, fun ℓ hc => by simp only [Val.containsLoan, Bool.or_eq_true] at hc ⊢; exact hc.elim (fun h => .inl (.inl h)) (fun h => (p5 ℓ h).imp_left Or.inr)⟩
  | loanShr _ _ =>
    intro _ _ vh _ _ _ hns hl _ _; rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, _, rfl⟩
    · cases hl
    · rw [Val.lookup_prepend] at hl; cases δ₀ <;> simp only [Val.lookup] at hl <;> try contradiction
      rw [valHole_insideSharedValue_prepend] at hns; simp [ValStep.isShared] at hns
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | symB _ _ | ignored _ =>
    intro _ _ vh _ _ _ _ hl _ _; rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, _, rfl⟩
    · cases hl
    · rw [Val.lookup_prepend] at hl; cases δ₀ <;> cases hl

private theorem valHasNoBorrowMutAndLoans_false_of_lookup_borrowMut :
    ∀ {v_r : Val} {vh : ValHole} {ℓ₀ : Loan} {v₀ : Val}, v_r.lookup vh = some (.borrowMut ℓ₀ v₀) → valHasNoBorrowMutAndLoans v_r = Bool.false := by
  intro v_r; induction v_r with
  | pair a b iha ihb =>
    intro vh _ _ hl; rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, _, rfl⟩
    · simp [Val.lookup] at hl
    · rw [Val.lookup_prepend] at hl; cases δ₀ <;> simp only [Val.lookup] at hl <;> try contradiction
      · simp [valHasNoBorrowMutAndLoans, iha hl]
      · simp [valHasNoBorrowMutAndLoans, ihb hl]
  | left _ _ ih | right _ _ ih =>
    intro vh _ _ hl; rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, _, rfl⟩
    · simp [Val.lookup] at hl
    · rw [Val.lookup_prepend] at hl; cases δ₀ <;> simp only [Val.lookup] at hl <;> first | contradiction | exact ih hl
  | borrowMut _ _ | loanShr _ _ => intro _ _ _ _; rfl
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | symB _ _ | ignored _ =>
    intro vh _ _ hl; rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, _, rfl⟩
    · simp [Val.lookup] at hl
    · rw [Val.lookup_prepend] at hl; cases δ₀ <;> cases hl

private theorem holeToITreeState_ne_none_of_canMove {E : LeanDev.ITree.Effect} {Ω : State} {h : Hole} {v : Val}
    (hna : h.insideAbs = Bool.false) (hlook : Ω.lookup h = some v) (hmove : v.canMove = Bool.true) (hnoSymB : v.hasNoSymB = Bool.true) :
    ∃ f_h, holeToITreeState (E := E) Ω h = some f_h := by
  have hstrip : v.stripLoans = v := by
    have hno := (canMove_hasNoSymB_props hmove hnoSymB).1; cases v <;> simp [Val.hasOuterLoan] at hno <;> rfl
  obtain ⟨f, hf⟩ := evalHoleITree_ne_none (E := E) hna
  dsimp only [holeToITreeState]; rw [hlook, Option.map_some, hstrip]
  cases v with
  | bot _ | loanMut _ _ => simp [Val.canMove, Val.canTakeMutBor] at hmove
  | sym _ _ | symB _ _ => exact ⟨_, rfl⟩
  | borrowMut _ w => cases w <;> exact ⟨_, by first | rfl | exact hf⟩
  | lit _ | rawPtr _ _ _ | pair _ _ | left _ _ | right _ _ | loanShr _ _ | borrowShr _ _ | borrowRes _ _ | ignored _ => exact ⟨f, hf⟩

private theorem ownValLoanFrac_bor_isSome_eq_containsBorrowShrRes {γt : LLBC.ThreadId} {L : Loan → LLBC.Loan} {S : ShrCtx} {ρ : DataEnv} {S_sym : SymCtx} :
    ∀ {v : Val} {fb fl : FracMap} {v_llbc : LLBC.Val} {hv : DataVal},
      v.canMove = Bool.true → v.hasNoSymB = Bool.true →
      OwnValLoanFrac (GF := GF) γt L S ρ fb fl v v_llbc hv S_sym ⊢ ⌜∀ ℓ, (fb ℓ).isSome = v.containsBorrowShrRes ℓ⌝
  | .lit _, _, _, _, _, _, _ | .rawPtr _ _ _, _, _, _, _, _, _ => by dsimp only [OwnValLoanFrac]; iintro %⟨_, _, rfl, _⟩; ipureintro; intro _; rfl
  | .sym _ _, _, _, _, _, _, _ => by dsimp only [OwnValLoanFrac]; iintro %⟨_, _, _, rfl, _⟩; ipureintro; intro _; rfl
  | .borrowShr ℓ' _, _, _, _, _, _, _ => by
    dsimp only [OwnValLoanFrac]; iintro ⟨%q, %a, %u, %hs, %hp, _, _⟩; rcases hp with ⟨_, _, _, rfl, _⟩; ipureintro; intro ℓ
    by_cases he : ℓ = ℓ' <;> simp [he, FracMap.single, Val.containsBorrowShrRes]
  | .borrowMut _ w, _, _, _, _, hm, hn => by
    dsimp only [OwnValLoanFrac]; iintro ⟨%v_in, _, Hw⟩; ihave %ih' := ownValLoanFrac_bor_isSome_eq_containsBorrowShrRes (v := w) hm hn $$ Hw; ipureintro; exact ih'
  | .left w _, _, _, _, _, hm, hn | .right w _, _, _, _, _, hm, hn => by
    dsimp only [OwnValLoanFrac]; iintro ⟨%v₀, %τ₁, %hv₀, _, Hw⟩; ihave %ih' := ownValLoanFrac_bor_isSome_eq_containsBorrowShrRes (v := w) hm hn $$ Hw; ipureintro; exact ih'
  | .pair v₀ v₁, _, _, _, _, hm, hn => by
    simp only [Val.canMove, Val.canTakeMutBor, Val.hasNoSymB, Bool.and_eq_true] at hm hn
    dsimp only [OwnValLoanFrac]; iintro ⟨%u₀, %u₁, %hv₀, %hv₁, %fb₀, %fb₁, %fl₀, %fl₁, %hp, H₀, H₁⟩; rcases hp with ⟨_, _, rfl, _⟩
    ihave %ih0 := ownValLoanFrac_bor_isSome_eq_containsBorrowShrRes (v := v₀) hm.1 hn.1 $$ H₀
    ihave %ih1 := ownValLoanFrac_bor_isSome_eq_containsBorrowShrRes (v := v₁) hm.2 hn.2 $$ H₁
    ipureintro; intro ℓ; simp only [FracMap.add, Val.containsBorrowShrRes, ← ih0 ℓ, ← ih1 ℓ]; cases fb₀ ℓ <;> cases fb₁ ℓ <;> rfl
  | .bot _, _, _, _, _, hm, _ | .loanMut _ _, _, _, _, _, hm, _ | .loanShr _ _, _, _, _, _, hm, _
  | .borrowRes _ _, _, _, _, _, hm, _ | .ignored _, _, _, _, _, hm, _ => by simp [Val.canMove, Val.canTakeMutBor] at hm
  | .symB _ _, _, _, _, _, _, hn => by simp [Val.hasNoSymB] at hn

private theorem valMatchesLLBCShr_congr_sym {L : Loan → LLBC.Loan} {S : ShrCtx} {ρ₀ ρ₁ : DataEnv} {S_sym₀ S_sym₁ : SymCtx} :
    ∀ {v : Val} {u_pl : LLBC.Val} {hv : DataVal},
      (∀ σ, v.containsSym σ = Bool.true → ρ₁.lookup? (.sym σ) = ρ₀.lookup? (.sym σ) ∧ S_sym₁ σ = S_sym₀ σ) →
      ValMatchesLLBCShr L S ρ₀ v u_pl hv S_sym₀ → ValMatchesLLBCShr L S ρ₁ v u_pl hv S_sym₁
  | .lit _, _, _, _, h | .rawPtr _ _ _, _, _, _, h | .bot _, _, _, _, h | .loanMut _ _, _, _, _, h
  | .borrowShr _ _, _, _, _, h | .borrowRes _ _, _, _, _, h | .ignored _, _, _, _, h => h
  | .sym σ _, _, _, hc, ⟨hρ, hsp, hsz⟩ => ⟨(hc σ (by simp [Val.containsSym])).1.trans hρ, hsp, hsz⟩
  | .symB σ _, _, _, hc, ⟨shr, hρ, hS, hm, ht, hsz⟩ => have c := hc σ (by simp [Val.containsSym]); ⟨shr, c.1.trans hρ, c.2.trans hS, hm, ht, hsz⟩
  | .left _ _, _, _, hc, ⟨v₀, τ₁, hv₀, hu, hsz, hhv, hw⟩ => ⟨v₀, τ₁, hv₀, hu, hsz, hhv, valMatchesLLBCShr_congr_sym hc hw⟩
  | .right _ _, _, _, hc, ⟨v₀, τ₀, hv₀, hu, hsz, hhv, hw⟩ => ⟨v₀, τ₀, hv₀, hu, hsz, hhv, valMatchesLLBCShr_congr_sym hc hw⟩
  | .borrowMut _ _, _, _, hc, ⟨v_in, hu, hw⟩ => ⟨v_in, hu, valMatchesLLBCShr_congr_sym hc hw⟩
  | .loanShr _ _, _, _, hc, ⟨hS, hw⟩ => ⟨hS, valMatchesLLBCShr_congr_sym hc hw⟩
  | .pair _ _, _, _, hc, ⟨u₀, u₁, hv₀, hv₁, hu, hhv, h0, h1⟩ =>
    ⟨u₀, u₁, hv₀, hv₁, hu, hhv, valMatchesLLBCShr_congr_sym (fun s hs => hc s (by simp [Val.containsSym, hs])) h0,
      valMatchesLLBCShr_congr_sym (fun s hs => hc s (by simp [Val.containsSym, hs])) h1⟩

private theorem lookupSlotDataVal_cons_ne {k₁ k₂ : SlotKey × DataTy} {dv : DataVal}
    {rest : List ((SlotKey × DataTy) × DataVal)} (hne : k₁ ≠ k₂) :
    lookupSlotDataVal ((k₁, dv) :: rest) k₂ = lookupSlotDataVal rest k₂ := by
  dsimp only [lookupSlotDataVal, List.findSome?]; simp [beq_false_of_ne hne]

private theorem map_lookupSlotDataVal_of_nodup :
    ∀ {t : List ((SlotKey × DataTy) × DataVal)}, (t.map Prod.fst).Nodup → (t.map Prod.fst).map (lookupSlotDataVal t) = t.map Prod.snd
  | [], _ => rfl
  | (k, dv) :: rest, hnd => by
    rw [List.map_cons, List.nodup_cons] at hnd
    have htl : (rest.map Prod.fst).map (lookupSlotDataVal ((k, dv) :: rest)) = (rest.map Prod.fst).map (lookupSlotDataVal rest) :=
      List.map_congr_left fun k' hk' => lookupSlotDataVal_cons_ne (fun heq => hnd.1 (by dsimp only; exact heq ▸ hk'))
    simp only [List.map_cons, show lookupSlotDataVal ((k, dv) :: rest) k = dv by simp [lookupSlotDataVal], htl, map_lookupSlotDataVal_of_nodup hnd.2]

private theorem absProjShrInputs_projLoans_regions {γt : LLBC.ThreadId} {S_sym : SymCtx}
    {σ : SymId} {τ : Ty} {u_llbc : LLBC.Val} {shr : ShrList} (hS : S_sym σ = some (.owned u_llbc shr)) :
    ∀ rs : List RegionVar, absProjShrInputs (GF := GF) γt S_sym (rs.map fun r => .projLoans σ τ [r]) ⊢ [∗list] r ∈ rs, ProjResShr γt [r] shr τ u_llbc
  | [] => .rfl
  | r :: rest => by
    simp only [List.map_cons, absProjShrInputs, projShrAtom, hS, SymReal.shrOrig, SymReal.lv]; iintro ⟨Hhd, Htl⟩
    iapply BI.BigSepL.bigSepL_cons.mpr; isplitl [Hhd]; · iexact Hhd
    · iapply (absProjShrInputs_projLoans_regions hS rest); iexact Htl

private theorem absProjMutInputs_projLoans_regions {γt : LLBC.ThreadId} {S_sym : SymCtx}
    {σ : SymId} {τ : Ty} {u_llbc : LLBC.Val} {shr : ShrList} (hS : S_sym σ = some (.owned u_llbc shr)) :
    ∀ {rs : List RegionVar} {inVals : List DataVal}, rs.Nodup →
      let inTable := ((rs.map fun r => .projLoans σ τ [r]).filterMap AbsProj.projLoansSlotData?).zip inVals
      let regVals := rs.filterMap fun r => match giveBackDataTy? [r] τ with | some dty => some (r, lookupSlotDataVal inTable (.symProj σ [r], dty)) | none => none
      absProjMutInputs (GF := GF) γt S_sym (rs.map fun r => .projLoans σ τ [r]) inVals ⊢
        ⌜(regVals.map Prod.fst).Nodup ∧ (∀ r ∈ rs, (giveBackDataTy? [r] τ).isSome = Bool.true → ∃ dv, (r, dv) ∈ regVals)⌝ ∗
        ([∗list] p ∈ regVals, ProjResMut γt [p.1] τ u_llbc p.2)
  | [], [], _ => by
    simp only [List.map_nil, List.filterMap_nil]; iintro _; isplit
    · ipureintro; exact ⟨List.nodup_nil, fun _ h => nomatch h⟩
    · iapply BI.BigSepL.bigSepL_nil.mpr; ipureintro; trivial
  | [], _ :: _, _ => by simp only [List.map_nil, absProjMutInputs]; iintro %hf; cases hf
  | r :: rest, inVals, hnd => by
    rw [List.nodup_cons] at hnd
    have filterMap_congr : ∀ {α β : Type} {xs : List α} {f g : α → Option β}, (∀ x ∈ xs, f x = g x) → xs.filterMap f = xs.filterMap g := fun {α β xs f g} hfg => by
      induction xs with | nil => rfl | cons x xs ih => simp only [List.filterMap_cons, hfg x List.mem_cons_self, ih (fun y hy => hfg y (List.mem_cons_of_mem _ hy))]
    cases hg : giveBackDataTy? [r] τ with
    | none =>
      have happ_none : ∀ (xs : List AbsProj) (vs : List DataVal), absProjMutInputs (GF := GF) γt S_sym (.projLoans σ τ [r] :: xs) vs = absProjMutInputs (GF := GF) γt S_sym xs vs :=
        fun xs vs => by cases vs <;> simp [absProjMutInputs, hg]
      dsimp only; rw [List.map_cons, happ_none]; simp only [List.filterMap_cons, AbsProj.projLoansSlotData?, hg, Option.map_none]; iintro H
      icases absProjMutInputs_projLoans_regions hS (rs := rest) (inVals := inVals) hnd.2 $$ H with ⟨⟨%hnd_r, %hsub_r⟩, Hreg⟩; isplit
      · ipureintro; refine ⟨hnd_r, fun r' hm hg' => ?_⟩; rcases List.mem_cons.mp hm with rfl | htl; · simp [hg] at hg'
        · exact hsub_r r' htl hg'
      · iexact Hreg
    | some dty =>
      cases inVals with
      | nil => dsimp only; rw [List.map_cons]; simp only [absProjMutInputs, hg]; iintro %hf; cases hf
      | cons hv tl =>
        have happ_some : ∀ (xs : List AbsProj) (vs : List DataVal), absProjMutInputs (GF := GF) γt S_sym (.projLoans σ τ [r] :: xs) (hv :: vs) =
            iprop(projMutAtom γt S_sym σ τ [r] hv ∗ absProjMutInputs γt S_sym xs vs) := fun _ _ => by simp [absProjMutInputs, hg]
        dsimp only; rw [List.map_cons, happ_some]; simp only [AbsProj.projLoansSlotData?, hg, List.filterMap_cons, Option.map_some, List.zip_cons_cons]
        have hhd_val : lookupSlotDataVal (((SlotKey.symProj σ [r], dty), hv) ::
            ((rest.map fun r => AbsProj.projLoans σ τ [r]).filterMap AbsProj.projLoansSlotData?).zip tl) (SlotKey.symProj σ [r], dty) = hv := by simp [lookupSlotDataVal]
        have hreg_congr :
            (rest.filterMap fun r' => match giveBackDataTy? [r'] τ with
              | some dty' => some (r', lookupSlotDataVal (((SlotKey.symProj σ [r], dty), hv) :: ((rest.map fun r => AbsProj.projLoans σ τ [r]).filterMap AbsProj.projLoansSlotData?).zip tl) (SlotKey.symProj σ [r'], dty'))
              | none => none) =
            (rest.filterMap fun r' => match giveBackDataTy? [r'] τ with
              | some dty' => some (r', lookupSlotDataVal (((rest.map fun r => AbsProj.projLoans σ τ [r]).filterMap AbsProj.projLoansSlotData?).zip tl) (SlotKey.symProj σ [r'], dty'))
              | none => none) := by
          refine filterMap_congr fun r' hr' => ?_; cases giveBackDataTy? [r'] τ with | none => rfl | some dty' =>
            dsimp only; rw [lookupSlotDataVal_cons_ne (fun heq => by cases heq; exact hnd.1 hr')]
        have hproj_hd : projMutAtom (GF := GF) γt S_sym σ τ [r] hv = ProjResMut γt [r] τ u_llbc hv := by simp [projMutAtom, hS]
        rw [hproj_hd]; iintro ⟨Hhd, Htl⟩
        icases absProjMutInputs_projLoans_regions hS (rs := rest) (inVals := tl) hnd.2 $$ Htl with ⟨⟨%hnd_r, %hsub_r⟩, Hreg⟩
        rw [hhd_val, hreg_congr]; isplit
        · ipureintro; refine ⟨?_, fun r' hm hg' => ?_⟩
          · rw [List.map_cons, List.nodup_cons]; refine ⟨fun hm => hnd.1 ?_, hnd_r⟩
            obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hm; obtain ⟨r', hr', hfr'⟩ := List.mem_filterMap.mp hp
            cases hgt : giveBackDataTy? [r'] τ <;> rw [hgt] at hfr' <;> cases hfr'; exact hr'
          · rcases List.mem_cons.mp hm with rfl | htl; · exact ⟨hv, List.mem_cons_self⟩
            · exact (hsub_r r' htl hg').imp fun _ h => List.mem_cons_of_mem _ h
        · iapply BI.BigSepL.bigSepL_cons.mpr; iframe Hhd Hreg

private theorem absProjMutOutputs_emp_of_noProjBorrows_proj {γt : LLBC.ThreadId} {S_sym : SymCtx} :
    ∀ {ps : List AbsProj}, (∀ σ τ R, AbsProj.projBorrows σ τ R ∈ ps → False) → absProjMutOutputs (GF := GF) γt S_sym ps [] = iprop(emp)
  | [], _ => rfl
  | .projLoans _ _ _ :: ps, h
  | .pendingProjLoans _ _ _ :: ps, h | .pendingProjBorrows _ _ _ :: ps, h => absProjMutOutputs_emp_of_noProjBorrows_proj (ps := ps) fun s t r hm => h s t r (List.mem_cons_of_mem _ hm)
  | .projBorrows σ τ R :: _, h => False.elim (h σ τ R List.mem_cons_self)

private theorem state_update_nonAbs_spec {Ω Ω_mid : State} {h : Hole} {v w : Val}
    (hnotInAbs : h.insideAbs = Bool.false) (hlook : Ω.lookup h = some v) (hupd : Ω.update h w = some Ω_mid) :
    ∃ id_r v_r v_r', h.root = .id id_r ∧ Ω id_r = some v_r ∧ v_r.lookup (holeToValHole h) = some v ∧ v_r.update (holeToValHole h) w = some v_r' ∧ Ω_mid = Ω.set id_r v_r' := by
  have hroot_id : ∀ h' : Hole, h'.insideAbs = Bool.false → ∃ id_r, h'.root = .id id_r := by
    intro h' hn; induction h' with | id id_r => exact ⟨id_r, rfl⟩ | abs _ _ => simp [Hole.insideAbs] at hn | step _ _ ih => exact ih hn
  obtain ⟨id_r, hr_eq⟩ := hroot_id h hnotInAbs
  rcases State.update_eq_root_cases hupd with ⟨id, hid, _, rfl⟩ | ⟨v_r, v_r', hlook_r, hv_upd, hrupd⟩
  · subst hid; cases hr_eq; refine ⟨id_r, v, w, rfl, hlook, by simp [holeToValHole, Val.lookup], by simp [holeToValHole, Val.update], rfl⟩
  · simp only [Hole.ofRoot, hr_eq, State.lookup, State.update, Option.some.injEq] at hlook_r hrupd
    have hvl : v_r.lookup (holeToValHole h) = some v := by
      have hl := hlook; rw [← ofRoot_append_holeToValHole h, State.lookup_append (by simpa [Hole.ofRoot, hr_eq, State.lookup] using hlook_r)] at hl; exact hl
    exact ⟨id_r, v_r, v_r', hr_eq, hlook_r, hvl, hv_upd, hrupd.symm⟩

/-! ## Section 2: `A_outer`, `A_pipe`, and `A_main` Entry Constructors -/

private def joinNestedCtx {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    (γ_sync : GName) (ctx : NestedResCtx GF)
    (ℓ₀ ℓ_pp : Loan) (id_outer id_pipe id_main : AbsId) : NestedResCtx GF :=
  { resBor := fun ℓ v shr =>
      if ℓ == ℓ₀ then iprop(γ_sync ↪◯MAP[(RtLoc.anon 0)]{.discard} LLBC.Val.pair v (encodeShrList shr))
      else ctx.resBor ℓ v shr
    resLoan := fun ℓ v shr hv =>
      if ℓ == ℓ_pp then iprop(γ_sync ↪◯MAP[(RtLoc.anon 0)]{.discard} LLBC.Val.pair v (encodeShrList shr))
      else ctx.resLoan ℓ v shr hv
    consumers := fun pid =>
      if pid == id_outer then [id_pipe]
      else if pid == id_pipe then [id_main]
      else if pid == id_main then []
      else ctx.consumers pid
    edgeChildTys := fun pid cid =>
      if pid == id_outer || pid == id_pipe || pid == id_main then [] else ctx.edgeChildTys pid cid
    remAbs := fun pid cid outs =>
      if pid == id_outer || pid == id_pipe || pid == id_main then iprop(emp) else ctx.remAbs pid cid outs
    remAbsShr := fun pid cid =>
      if pid == id_outer || pid == id_pipe || pid == id_main then iprop(emp) else ctx.remAbsShr pid cid
    loanChildSlot? := ctx.loanChildSlot? }

private theorem distinctRegions_nodup_and_mem (τ : Ty) :
    τ.distinctRegions.Nodup ∧ ∀ r, r ∈ τ.distinctRegions ↔ r ∈ τ.allRegions := by
  have haux : ∀ (f : List RegionVar → List RegionVar → List RegionVar),
      (∀ seen, f seen [] = []) →
      (∀ seen ρ rs, f seen (ρ :: rs) = if seen.contains ρ then f seen rs else ρ :: f (ρ :: seen) rs) →
      ∀ rs seen, seen.Nodup → (f seen rs).Nodup ∧ ∀ r, r ∈ f seen rs ↔ r ∈ rs ∧ r ∉ seen := by
    intro f hf0 hf1 rs; induction rs with
    | nil => intro seen _; rw [hf0]; exact ⟨List.nodup_nil, by simp⟩
    | cons x xs ih =>
      intro seen hnd; rw [hf1]; by_cases hmem : x ∈ seen
      · obtain ⟨h1, h2⟩ := ih seen hnd
        simp only [List.contains_iff_mem.mpr hmem, ↓reduceIte]
        exact ⟨h1, fun r => by rw [h2, List.mem_cons]; exact ⟨fun ⟨hx, hs⟩ => ⟨.inr hx, hs⟩,
          fun ⟨hr, hs⟩ => ⟨hr.resolve_left (fun he => hs (he ▸ hmem)), hs⟩⟩⟩
      · have hc : seen.contains x = false := Bool.eq_false_iff.mpr fun h => hmem (List.contains_iff_mem.mp h)
        obtain ⟨h1, h2⟩ := ih (x :: seen) (List.nodup_cons.mpr ⟨hmem, hnd⟩)
        simp only [hc, Bool.false_eq_true, ↓reduceIte, List.nodup_cons]
        exact ⟨⟨fun hm => ((h2 x).mp hm).2 List.mem_cons_self, h1⟩, fun r => by
          simp only [List.mem_cons, h2, not_or]; constructor
          · rintro (he | h)
            · subst he; exact ⟨.inl rfl, hmem⟩
            · exact ⟨.inr h.1, h.2.2⟩
          · rintro ⟨hr, hs⟩; exact if hrx : r = x then .inl hrx else .inr ⟨hr.resolve_left hrx, hrx, hs⟩⟩
  simpa [Ty.distinctRegions] using haux _ (fun _ => rfl) (fun _ _ _ => rfl) τ.allRegions [] List.nodup_nil

private theorem joinNested_outer_entry {γt : LLBC.ThreadId} {M : CoPset}
    {L' : Loan → LLBC.Loan} {S : ShrCtx} {S_sym' : SymCtx} {ρ' : SemEnv Eff}
    {ctx : NestedResCtx GF} {γ_sync : GName} {ℓ₀ ℓ_pp : Loan} {τ_in : Ty}
    {id_outer id_pipe id_main : AbsId} {regions_outer : List RegionVar}
    (hbor : τ_in.hasBorrows = Bool.true) (hflat : τ_in.flatMut = Bool.true)
    (hL_eq : L' ℓ_pp = L' ℓ₀) (hget : ρ'.getBack id_outer = some (fun inVals => .ret inVals))
    (hnoStaticReg : regions_outer.contains LLBCSharp.staticRegion = Bool.false) :
    let ctx' := joinNestedCtx γ_sync ctx ℓ₀ ℓ_pp id_outer id_pipe id_main
    let A_outer : RegionAbs := { absId := id_outer, regions := regions_outer, vals := [.borrowMut ℓ₀ (.ignored τ_in), .loanMut ℓ_pp τ_in], projs := [], waitsOn := [], edgeOutTys := [(id_pipe, [])] }
    (γ_sync ↪●MAP (∅ : RtStateF LLBC.Val)) ⊢ OwnAbsEntryNested (GF := GF) γt M L' S S_sym' ρ' ctx' FracMap.empty FracMap.empty A_outer := by
  intro ctx' A_outer
  have hns : A_outer.isStatic = Bool.false := by
    cases hs : A_outer.isStatic
    · rfl
    · rw [LLBCSharp.RegionAbs.contains_staticRegion_of_isStatic hs] at hnoStaticReg; cases hnoStaticReg
  iintro Hauth; dsimp only [OwnAbsEntryNested]; rw [hns]; simp only [Bool.false_eq_true, ↓reduceIte]; isplitl []
  · iapply TriplesAddrAgree.of_empty; rintro _ _ _ ⟨_, hz, hT⟩
    rcases List.mem_cons.mp hz with rfl | hz
    · cases hT
    · rcases List.mem_singleton.mp hz with rfl; cases hT
  iexists (fun inVals => .ret inVals), [], [], iprop(emp), iprop(emp), iprop(γ_sync ↪●MAP (∅ : RtStateF LLBC.Val))
  isplitl []; · ipureintro; exact ⟨hget, (fun _ h => by simp [FracMap.empty] at h), (fun _ h => by cases h), (fun _ h => by cases h)⟩
  isplitl []; · simp [rawShrTokBag]; ipureintro; trivial
  isplitl []; · ipureintro; trivial
  isplitl []; · ipureintro; trivial
  isplitl [Hauth]; · iexact Hauth
  dsimp only [InterpAbsNested]; isplitl []; · ipureintro; intro _; simp [FracMap.empty, A_outer, RegionAbs.containsTopBorrowShrRes, Val.containsTopBorrowShrRes]
  isplit
  · iintro _ %ls_in ⟨%hls, _⟩ Hshr _ _ _ _ _ _; imodintro; iexists ls_in; isplitl []; · ipureintro; exact ⟨hls, fun _ h => by simp [FracMap.empty] at h⟩
    iframe Hshr; isplitl [] <;> (simp [A_outer, ctx', joinNestedCtx, absProjShrOutputs, absPendingProjShrOutputs, absChildOutShrOutputs, extraShrEval]; ipureintro; trivial)
  · iintro %allIns %nestedIns %Φ_panic %Ψ %ls_in ⟨%hallLen, %hls, _⟩ Hwp Hmut _ _ _ _ _ Hauth _ _ Hshr _ _ _
    have hns_in : isNestedMutSlot τ_in = Bool.true := by simp [isNestedMutSlot, hbor, Ty.flatMut_imp_nestedMutShapeOk hflat]
    have hmut_tys : regionAbsLoanMutTys A_outer = [(ℓ_pp, τ_in)] := by simp [A_outer, regionAbsLoanMutTys, activeLoanMutTys]
    have hbor_tys : regionAbsBorrowMutTys A_outer = [(ℓ₀, τ_in)] := by simp [A_outer, regionAbsBorrowMutTys, activeBorrowMutTys, Val.ty]
    have hin_len : (A_outer.allInSlotData ctx'.edgeChildTys).length = 1 := by
      simp [A_outer, RegionAbs.allInSlotData, RegionAbs.inSlotData, RegionAbs.loansMutData, RegionAbs.projLoansData, RegionAbs.pendingProjLoansData, RegionAbs.childOutSlotData, Val.activeLoansMutI]
    rw [hin_len] at hallLen; rcases allIns with _ | ⟨hv, _ | _⟩ <;> try cases hallLen
    have htake : ([hv] : List DataVal).take A_outer.numLoansMut = [hv] := by simp [A_outer, RegionAbs.numLoansMut, RegionAbs.numLoansMutI, RegionAbs.loansMutI, Val.activeLoansMutI]
    irevert Hmut; rw [htake, hmut_tys]; dsimp only [absMutLoanInputsNested]; rw [hns_in]; simp only [↓reduceIte]
    rcases nestedIns with _ | ⟨⟨v_gb, shr_gb⟩, _ | _⟩
    · iintro Hbot; iapply BI.false_elim; iexact Hbot
    · iintro ⟨Hatom, _⟩
      imod (Iris.ghost_map_insert_persist (H := RtStateF) (RtLoc.anon 0) (LLBC.Val.pair v_gb (encodeShrList shr_gb))
          (Iris.Std.LawfulPartialMap.get?_empty (M := RtStateF) (RtLoc.anon 0))) $$ Hauth with ⟨_, #Hfrag⟩
      irevert Hwp; dsimp only [LeanDev.ITree.Iris.wpMWithFail]; rw [LeanDev.ITree.Iris.wpWithFail_ret]; iintro Hwp
      imod Hwp with HΨ; imodintro; iexists [hv], ls_in
      isplitl []; · ipureintro; exact ⟨by simp [A_outer, RegionAbs.allOutSlotData, RegionAbs.outSlotData, RegionAbs.borrowsMutData, RegionAbs.projBorrowsData, RegionAbs.pendingProjBorrowsData, Val.activeBorrowsMutI, NestedResCtx.childTys, ctx', joinNestedCtx], hls, fun _ h => by simp [FracMap.empty] at h⟩
      iframe HΨ
      isplitl [Hatom]
      · rw [hbor_tys]; simp only [A_outer, RegionAbs.allOutSlotData, RegionAbs.outSlotData, RegionAbs.borrowsMutData, RegionAbs.borrowsMutI, RegionAbs.projBorrowsData, RegionAbs.pendingProjBorrowsData, RegionAbs.numBorrowsMut, RegionAbs.numBorrowsMutI, Val.activeBorrowsMutData, Val.activeBorrowsMutI, Val.ty, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.filterMap_nil, List.map_cons, List.map_nil, List.length_cons, List.length_nil, Nat.zero_add, List.take_succ_cons, List.take_zero, absMutBorrowOutputsNested, hns_in, ↓reduceIte]
        icases Hatom with ⟨Hloan, Hbag, %Hpure⟩; isplitr []
        · iexists v_gb, shr_gb; rw [← hL_eq]; iframe Hloan Hbag; isplitl []; · simp [ctx', joinNestedCtx]; iexact Hfrag
          · ipureintro; exact Hpure
        · ipureintro; trivial
      isplitl []; · simp [A_outer, RegionAbs.numBorrowsMut, RegionAbs.numBorrowsMutI, RegionAbs.borrowsMutI, RegionAbs.numOutSlots, RegionAbs.outSlotData, RegionAbs.borrowsMutData, RegionAbs.projBorrowsData, Val.activeBorrowsMutI, absProjMutOutputs]; ipureintro; trivial
      isplitl []; · simp [A_outer, RegionAbs.numOutSlots, RegionAbs.outSlotData, RegionAbs.borrowsMutData, RegionAbs.projBorrowsData, Val.activeBorrowsMutI, absPendingProjOutputs]; ipureintro; trivial
      isplitl []; · simp only [absNestedLoanResiduals, hns_in, ↓reduceIte, ctx', joinNestedCtx, beq_self_eq_true]; isplitl []; · iexact Hfrag
                    · ipureintro; trivial
      isplitl []; · rw [show [hv].drop A_outer.allOutSlotData.length = [] by simp [A_outer, RegionAbs.allOutSlotData, RegionAbs.outSlotData, RegionAbs.borrowsMutData, RegionAbs.projBorrowsData, RegionAbs.pendingProjBorrowsData, Val.activeBorrowsMutI]]; simp [A_outer, ctx', joinNestedCtx, absChildOutOutputs]; ipureintro; trivial
      isplitl []; · simp [A_outer, ctx', joinNestedCtx, absChildOutShrOutputs]; ipureintro; trivial
      iframe Hshr
      isplitl []; · simp [A_outer, absProjShrOutputs]; ipureintro; trivial
      isplitl []; · simp [A_outer, ctx', joinNestedCtx, extraOutsEval]; ipureintro; trivial
      · simp [extraShrEval]; ipureintro; trivial
    · iintro ⟨_, Hbot⟩; irevert Hbot; dsimp only [absMutLoanInputsNested]; iintro Hbot; iapply BI.false_elim; iexact Hbot

private theorem joinNested_agree {ctx : NestedResCtx GF} {γ_sync : GName} {ℓ₀ ℓ_pp : Loan} {id_outer id_pipe id_main : AbsId} {v_new v_gb : LLBC.Val} {shr_new shr_gb : ShrList} {hv_gb : DataVal} :
    (joinNestedCtx γ_sync ctx ℓ₀ ℓ_pp id_outer id_pipe id_main).resBor ℓ₀ v_new shr_new -∗
    (joinNestedCtx γ_sync ctx ℓ₀ ℓ_pp id_outer id_pipe id_main).resLoan ℓ_pp v_gb shr_gb hv_gb -∗ ⌜v_new = v_gb ∧ ShrListSnapEq shr_new shr_gb⌝ := by
  dsimp only [joinNestedCtx]; simp only [beq_self_eq_true, ↓reduceIte]; iintro H1 H2
  icases (Iris.ghost_map_elem_agree (H := RtStateF) γ_sync (RtLoc.anon 0) .discard .discard (LLBC.Val.pair v_new (encodeShrList shr_new)) (LLBC.Val.pair v_gb (encodeShrList shr_gb))) $$ [$H1 $H2] with %heq
  injection heq with hv_eq henc; ipureintro; exact ⟨hv_eq, shrListSnapEq_of_encodeShrList_eq henc⟩

private theorem joinPipe_pendingShr_transfer {γt : LLBC.ThreadId} {M : CoPset} {ctx : NestedResCtx GF} {γ_sync : GName} {ℓ₀ ℓ_pp : Loan} {τ_in : Ty} {id_outer id_pipe id_main : AbsId} :
    ∀ rs : List RegionVar, absPendingProjShrInputs (GF := GF) γt (joinNestedCtx γ_sync ctx ℓ₀ ℓ_pp id_outer id_pipe id_main) (rs.map fun r => .pendingProjLoans ℓ₀ τ_in [r]) ⊢
      absPendingProjShrOutputs γt M (joinNestedCtx γ_sync ctx ℓ₀ ℓ_pp id_outer id_pipe id_main) (rs.map fun r => .pendingProjBorrows ℓ_pp τ_in [r])
  | [] => .rfl
  | r :: rs => by
    simp only [List.map_cons]; dsimp only [absPendingProjShrInputs, absPendingProjShrOutputs, pendingProjLoanShrAtom, pendingProjBorrowShrAtom]
    iintro ⟨⟨%v_new, %shr_new, Hres, Hshr⟩, Htl⟩; isplitr [Htl]
    · iintro %v_gb %shr_gb %hv_gb Hloan; icases joinNested_agree $$ Hres Hloan with ⟨%hv_eq, %hsnap⟩; subst hv_eq; imodintro; rw [← ProjResShr_congr_shrListSnapEq hsnap]; iexact Hshr
    · iapply joinPipe_pendingShr_transfer; iexact Htl

private theorem joinPipe_pendingMut_transfer {γt : LLBC.ThreadId} {M : CoPset} {ctx : NestedResCtx GF} {γ_sync : GName} {ℓ₀ ℓ_pp : Loan} {τ_in : Ty} {id_outer id_pipe id_main : AbsId} :
    ∀ (rs : List RegionVar) (inTable : List ((SlotKey × DataTy) × DataVal)) (hvs : List DataVal),
      absPendingProjInputs (GF := GF) γt (joinNestedCtx γ_sync ctx ℓ₀ ℓ_pp id_outer id_pipe id_main) (rs.map fun r => .pendingProjLoans ℓ₀ τ_in [r]) hvs ⊢
        absPendingProjOutputs γt M (joinNestedCtx γ_sync ctx ℓ₀ ℓ_pp id_outer id_pipe id_main) inTable (rs.map fun r => .pendingProjBorrows ℓ_pp τ_in [r]) hvs
  | [], _, [] => .rfl
  | [], _, _ :: _ => by simp only [List.map_nil]; dsimp only [absPendingProjInputs]; exact BI.false_elim
  | r :: rs, inTable, hvs => by
    simp only [List.map_cons]; dsimp only [absPendingProjInputs, absPendingProjOutputs]
    cases hg : giveBackDataTy? [r] τ_in with
    | none =>
      dsimp only [pendingProjLoanShrAtom, pendingProjBorrowShrAtom]; iintro ⟨⟨%v_new, %shr_new, Hres, Hshr⟩, Htl⟩; isplitr [Htl]
      · iintro %v_gb %shr_gb %hv_gb Hloan; icases joinNested_agree $$ Hres Hloan with ⟨%hv_eq, %hsnap⟩; subst hv_eq; imodintro; rw [← ProjResShr_congr_shrListSnapEq hsnap]; iexact Hshr
      · iapply joinPipe_pendingMut_transfer; iexact Htl
    | some _ =>
      cases hvs with
      | nil => exact BI.false_elim
      | cons _ _ =>
        dsimp only [pendingProjLoanAtom, pendingProjBorrowAtom]; iintro ⟨⟨%v_new, %shr_new, Hres, Hshr, Hmut⟩, Htl⟩; isplitr [Htl]
        · iintro %v_gb %shr_gb Hloan; icases joinNested_agree $$ Hres Hloan with ⟨%hv_eq, %hsnap⟩; subst hv_eq; imodintro; isplitl [Hshr]; · rw [← ProjResShr_congr_shrListSnapEq hsnap]; iexact Hshr
          · iexact Hmut
        · iapply joinPipe_pendingMut_transfer; iexact Htl

private theorem absPendingProjShrInputs_skip_borrows {γt : LLBC.ThreadId} {ctx : NestedResCtx GF} :
    ∀ {ps₁ ps₂ : List AbsProj}, (∀ p ∈ ps₂, p.isPendingProjLoans = Bool.false) → absPendingProjShrInputs (GF := GF) γt ctx (ps₁ ++ ps₂) = absPendingProjShrInputs γt ctx ps₁
  | [], ps₂, h => by induction ps₂ with | nil => rfl | cons p _ ih => have hp := h p List.mem_cons_self; cases p <;> simp [AbsProj.isPendingProjLoans] at hp; all_goals exact ih fun q hq => h q (List.mem_cons_of_mem _ hq)
  | p :: ps₁, ps₂, h => by have ih := absPendingProjShrInputs_skip_borrows (γt := γt) (ctx := ctx) (ps₁ := ps₁) (ps₂ := ps₂) h; cases p <;> simp [absPendingProjShrInputs, ih]

private theorem absPendingProjShrOutputs_skip_loans {γt : LLBC.ThreadId} {M : CoPset} {ctx : NestedResCtx GF} :
    ∀ {ps₁ ps₂ : List AbsProj}, (∀ p ∈ ps₁, p.isPendingProjBorrows = Bool.false) → absPendingProjShrOutputs (GF := GF) γt M ctx (ps₁ ++ ps₂) = absPendingProjShrOutputs γt M ctx ps₂
  | [], _, _ => rfl
  | p :: ps₁, _, h => by have hp := h p List.mem_cons_self; cases p <;> simp [AbsProj.isPendingProjBorrows] at hp; all_goals exact absPendingProjShrOutputs_skip_loans (ps₁ := ps₁) (fun q hq => h q (List.mem_cons_of_mem _ hq))

private theorem absPendingProjInputs_skip_borrows {γt : LLBC.ThreadId} {ctx : NestedResCtx GF} :
    ∀ {ps₁ ps₂ : List AbsProj} {hvs : List DataVal}, (∀ p ∈ ps₂, p.isPendingProjLoans = Bool.false) → absPendingProjInputs (GF := GF) γt ctx (ps₁ ++ ps₂) hvs = absPendingProjInputs γt ctx ps₁ hvs
  | [], ps₂, hvs, h => by induction ps₂ with | nil => cases hvs <;> rfl | cons p _ ih => have hp := h p List.mem_cons_self; cases hvs <;> (cases p <;> simp [AbsProj.isPendingProjLoans] at hp; all_goals exact ih (fun q hq => h q (List.mem_cons_of_mem _ hq)))
  | p :: ps₁, ps₂, _, h => by have ih : ∀ vs, absPendingProjInputs (GF := GF) γt ctx (ps₁ ++ ps₂) vs = absPendingProjInputs γt ctx ps₁ vs := fun vs => absPendingProjInputs_skip_borrows (hvs := vs) h; cases p <;> simp only [List.cons_append, absPendingProjInputs, ih]

private theorem absPendingProjOutputs_skip_loans {γt : LLBC.ThreadId} {M : CoPset} {ctx : NestedResCtx GF} {inTable : List ((SlotKey × DataTy) × DataVal)} :
    ∀ {ps₁ ps₂ : List AbsProj} {hvs : List DataVal}, (∀ p ∈ ps₁, p.isPendingProjBorrows = Bool.false) → absPendingProjOutputs (GF := GF) γt M ctx inTable (ps₁ ++ ps₂) hvs = absPendingProjOutputs γt M ctx inTable ps₂ hvs
  | [], _, _, _ => rfl
  | p :: ps₁, _, _, h => by have hp := h p List.mem_cons_self; cases p <;> simp [AbsProj.isPendingProjBorrows] at hp; all_goals exact absPendingProjOutputs_skip_loans (ps₁ := ps₁) (fun q hq => h q (List.mem_cons_of_mem _ hq))

private theorem joinNested_pipe_entry {γt : LLBC.ThreadId} {M : CoPset}
    {L' : Loan → LLBC.Loan} {S : ShrCtx} {S_sym' : SymCtx} {ρ' : SemEnv Eff}
    {ctx : NestedResCtx GF} {γ_sync : GName} {ℓ₀ ℓ_pp : Loan} {τ_in : Ty}
    {id_outer id_pipe id_main : AbsId} (hne_op : id_outer ≠ id_pipe)
    (hnoStaticTy : τ_in.containsRegion LLBCSharp.staticRegion = Bool.false) :
    let regs_in := τ_in.distinctRegions
    let ctx' := joinNestedCtx γ_sync ctx ℓ₀ ℓ_pp id_outer id_pipe id_main
    let A_pipe : RegionAbs :=
      { absId := id_pipe, regions := regs_in, vals := [],
        projs := regs_in.map (fun r => .pendingProjLoans ℓ₀ τ_in [r]) ++ regs_in.map (fun r => .pendingProjBorrows ℓ_pp τ_in [r]),
        waitsOn := [id_outer], edgeOutTys := [(id_main, [])] }
    let backPipe : BackClosure Eff := fun inVals =>
      let inTable := A_pipe.pendingProjLoansData.zip inVals
      .ret (regs_in.filterMap fun r => (giveBackDataTy? [r] τ_in).map fun dty => lookupSlotDataVal inTable (.pending ℓ₀ [r], dty))
    ρ'.getBack id_pipe = some backPipe →
    ⊢@{IProp GF} OwnAbsEntryNested γt M L' S S_sym' ρ' ctx' FracMap.empty FracMap.empty A_pipe := by
  intro regs_in ctx' A_pipe backPipe hget
  obtain ⟨hnd_reg, hmem_reg⟩ := distinctRegions_nodup_and_mem τ_in
  have hns : A_pipe.isStatic = Bool.false := by
    cases hs : A_pipe.isStatic
    · rfl
    · have hm := List.contains_iff_mem.mp (LLBCSharp.RegionAbs.contains_staticRegion_of_isStatic hs)
      rw [(Ty.mem_allRegions_iff_containsRegion LLBCSharp.staticRegion τ_in).mp ((hmem_reg LLBCSharp.staticRegion).mp hm)] at hnoStaticTy
      cases hnoStaticTy
  have hno_b : ∀ p ∈ regs_in.map (fun r => AbsProj.pendingProjBorrows ℓ_pp τ_in [r]), p.isPendingProjLoans = Bool.false := fun _ hp => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp hp; rfl
  have hno_l : ∀ p ∈ regs_in.map (fun r => AbsProj.pendingProjLoans ℓ₀ τ_in [r]), p.isPendingProjBorrows = Bool.false := fun _ hp => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp hp; rfl
  have hppl_eq : A_pipe.pendingProjLoansData = regs_in.filterMap fun r => (giveBackDataTy? [r] τ_in).map fun dty => (.pending ℓ₀ [r], dty) := by
    simp only [A_pipe, RegionAbs.pendingProjLoansData, List.filterMap_append]
    rw [show (regs_in.map fun r => AbsProj.pendingProjBorrows ℓ_pp τ_in [r]).filterMap AbsProj.pendingProjLoansSlotData? = [] by
      rw [List.filterMap_map]; simp [Function.comp_def, AbsProj.pendingProjLoansSlotData?], List.append_nil, List.filterMap_map]
    simp [Function.comp_def, AbsProj.pendingProjLoansSlotData?]
  have hppb_len : A_pipe.pendingProjBorrowsData.length = A_pipe.pendingProjLoansData.length := by
    rw [hppl_eq]; simp only [A_pipe, RegionAbs.pendingProjBorrowsData, List.filterMap_append]
    rw [show (regs_in.map fun r => AbsProj.pendingProjLoans ℓ₀ τ_in [r]).filterMap AbsProj.pendingProjBorrowsSlotData? = [] by
      rw [List.filterMap_map]; simp [Function.comp_def, AbsProj.pendingProjBorrowsSlotData?], List.nil_append, List.filterMap_map]
    induction regs_in with | nil => rfl | cons r _ ih => simp only [List.filterMap_cons, Function.comp_def, AbsProj.pendingProjBorrowsSlotData?] at ih ⊢; cases giveBackDataTy? [r] τ_in <;> simp [ih]
  have hnd_ppl : A_pipe.pendingProjLoansData.Nodup := by
    rw [hppl_eq]; have hnd_aux : ∀ rs : List RegionVar, rs.Nodup → (rs.filterMap fun r => (giveBackDataTy? [r] τ_in).map fun dty => (SlotKey.pending ℓ₀ [r], dty)).Nodup := by
      intro rs; induction rs with | nil => intro _; exact List.nodup_nil | cons r _ ih =>
        intro hr; rw [List.nodup_cons] at hr; simp only [List.filterMap_cons]; cases giveBackDataTy? [r] τ_in with | none => exact ih hr.2 | some _ =>
          simp only [Option.map_some, List.nodup_cons]; refine ⟨fun hm => hr.1 ?_, ih hr.2⟩
          obtain ⟨r', hr', hfr'⟩ := List.mem_filterMap.mp hm; cases hgt : giveBackDataTy? [r'] τ_in <;> rw [hgt] at hfr' <;> cases hfr'; exact hr'
    exact hnd_aux regs_in hnd_reg
  dsimp only [OwnAbsEntryNested]; rw [hns]; simp only [Bool.false_eq_true, ↓reduceIte]; isplitl []; · iapply TriplesAddrAgree.of_empty; rintro _ _ _ ⟨_, h, _⟩; cases h
  iexists backPipe, [], [], iprop(emp), iprop(emp), iprop(emp)
  isplitl []; · ipureintro; exact ⟨hget, (fun _ h => by simp [FracMap.empty] at h), (fun _ h => nomatch h), (fun _ h => nomatch h)⟩
  isplitl []; · simp [rawShrTokBag]; ipureintro; trivial
  isplitl []; · ipureintro; trivial
  isplitl []; · ipureintro; trivial
  isplitl []; · ipureintro; trivial
  dsimp only [InterpAbsNested]; isplitl []; · ipureintro; intro _; simp [FracMap.empty, A_pipe, RegionAbs.containsTopBorrowShrRes]
  isplit
  · iintro _ %ls_in ⟨%hls, _⟩ Hshr _ _ _ Hpend _ _; imodintro; iexists ls_in; isplitl []; · ipureintro; exact ⟨hls, fun _ h => by simp [FracMap.empty] at h⟩
    iframe Hshr; isplitl []
    · simp only [A_pipe]; iapply (absProjShrOutputs_emp_of_noProjBorrows (γt := γt) (S_sym := S_sym') fun _ _ _ hm => by
        cases List.mem_append.mp hm with | inl h => obtain ⟨_, _, hc⟩ := List.mem_map.mp h; cases hc | inr h => obtain ⟨_, _, hc⟩ := List.mem_map.mp h; cases hc); ipureintro; trivial
    isplitl [Hpend]
    · dsimp only [A_pipe]; rw [absPendingProjShrInputs_skip_borrows hno_b, absPendingProjShrOutputs_skip_loans hno_l]; iapply joinPipe_pendingShr_transfer; iexact Hpend
    · simp [A_pipe, ctx', joinNestedCtx, hne_op.symm, absChildOutShrOutputs, extraShrEval]; ipureintro; trivial
  · iintro %allIns %nestedIns %Φ_panic %Ψ %ls_in ⟨%hallLen, %hls, _⟩ Hwp Hmut Hpmut Hpend _ _ _ _ _ _ Hshr _ _ _
    have hpld_nil : A_pipe.projLoansData = [] := by simp only [A_pipe, RegionAbs.projLoansData, List.filterMap_append, List.filterMap_map]; simp [Function.comp_def, AbsProj.projLoansSlotData?]
    have hpbd_nil : A_pipe.projBorrowsData = [] := by simp only [A_pipe, RegionAbs.projBorrowsData, List.filterMap_append, List.filterMap_map]; simp [Function.comp_def, AbsProj.projBorrowsSlotData?]
    have hallIn_eq : A_pipe.allInSlotData ctx'.edgeChildTys = A_pipe.pendingProjLoansData := by simp [A_pipe, RegionAbs.allInSlotData, RegionAbs.inSlotData, RegionAbs.loansMutData, hpld_nil, RegionAbs.childOutSlotData, ctx', joinNestedCtx]
    rw [hallIn_eq] at hallLen
    have hback_eq : backPipe allIns = .ret allIns := by
      dsimp only [backPipe]; have hfst : (A_pipe.pendingProjLoansData.zip allIns).map Prod.fst = A_pipe.pendingProjLoansData := List.map_fst_zip (Nat.le_of_eq hallLen.symm)
      have hmap : ∀ t, (regs_in.filterMap fun r => (giveBackDataTy? [r] τ_in).map fun dty => lookupSlotDataVal t (.pending ℓ₀ [r], dty)) =
          ((regs_in.filterMap fun r => (giveBackDataTy? [r] τ_in).map fun dty => (.pending ℓ₀ [r], dty)).map (lookupSlotDataVal t)) := by
        intro t; induction regs_in with | nil => rfl | cons r _ ih => simp only [List.filterMap_cons]; cases giveBackDataTy? [r] τ_in <;> simp [ih]
      have hlu := map_lookupSlotDataVal_of_nodup (t := A_pipe.pendingProjLoansData.zip allIns) (by rw [hfst]; exact hnd_ppl)
      rw [hfst, List.map_snd_zip (Nat.le_of_eq hallLen)] at hlu; rw [hmap, ← hppl_eq, hlu]
    irevert Hwp; rw [hback_eq]; dsimp only [LeanDev.ITree.Iris.wpMWithFail]; rw [LeanDev.ITree.Iris.wpWithFail_ret]; iintro Hwp; imod Hwp with HΨ; imodintro
    have hallOut_eq : A_pipe.allOutSlotData = A_pipe.pendingProjBorrowsData := by simp [A_pipe, RegionAbs.allOutSlotData, RegionAbs.outSlotData, RegionAbs.borrowsMutData, hpbd_nil]
    have hnumOut : A_pipe.numOutSlots = 0 := by simp [RegionAbs.numOutSlots, RegionAbs.outSlotData, A_pipe, RegionAbs.borrowsMutData, hpbd_nil]
    have hnumIn : A_pipe.numInSlots = 0 := by simp [RegionAbs.numInSlots, RegionAbs.inSlotData, A_pipe, RegionAbs.loansMutData, hpld_nil]
    have hnbm : A_pipe.numBorrowsMut = 0 := by simp [A_pipe, RegionAbs.numBorrowsMut, RegionAbs.numBorrowsMutI, RegionAbs.borrowsMutI]
    iexists allIns, ls_in; isplitl []; · ipureintro; exact ⟨by simp [hallOut_eq, hppb_len, hallLen, A_pipe, NestedResCtx.childTys, ctx', joinNestedCtx, hne_op.symm], hls, fun _ h => by simp [FracMap.empty] at h⟩
    iframe HΨ
    isplitl []; · rw [hnbm, List.take_zero]; simp [A_pipe, regionAbsBorrowMutTys, absMutBorrowOutputsNested]; ipureintro; trivial
    isplitl []; · rw [hnumOut, hnbm, List.take_zero, List.drop_zero, absProjMutOutputs_emp_of_noProjBorrows_proj (fun _ _ _ hm => by
        cases List.mem_append.mp hm with | inl h => obtain ⟨_, _, hc⟩ := List.mem_map.mp h; cases hc | inr h => obtain ⟨_, _, hc⟩ := List.mem_map.mp h; cases hc)]; ipureintro; trivial
    isplitl [Hpend]
    · rw [show ((allIns.take A_pipe.allOutSlotData.length).drop A_pipe.numOutSlots) = allIns by rw [hallOut_eq, hppb_len, ← hallLen, List.take_length, hnumOut, List.drop_zero],
        show ((allIns.drop A_pipe.numInSlots).take A_pipe.pendingProjLoansData.length) = allIns by rw [hnumIn, List.drop_zero, ← hallLen, List.take_length]]
      dsimp only [A_pipe]; rw [absPendingProjInputs_skip_borrows hno_b, absPendingProjOutputs_skip_loans hno_l]; iapply joinPipe_pendingMut_transfer; iexact Hpend
    isplitl [Hmut]
    · irevert Hmut; rw [show regionAbsLoanMutTys A_pipe = [] by simp [A_pipe, regionAbsLoanMutTys], show A_pipe.numLoansMut = 0 by simp [A_pipe, RegionAbs.numLoansMut, RegionAbs.numLoansMutI, RegionAbs.loansMutI], List.take_zero]
      cases nestedIns with | nil => dsimp only [absMutLoanInputsNested, absNestedLoanResiduals]; iintro _; ipureintro; trivial | cons _ _ => dsimp only [absMutLoanInputsNested]; iintro Hbot; iapply BI.false_elim; iexact Hbot
    isplitl []; · rw [show allIns.drop A_pipe.allOutSlotData.length = [] by rw [hallOut_eq, hppb_len, ← hallLen, List.drop_length]]; simp [A_pipe, ctx', joinNestedCtx, hne_op.symm, absChildOutOutputs]; ipureintro; trivial
    isplitl []; · simp [A_pipe, ctx', joinNestedCtx, hne_op.symm, absChildOutShrOutputs]; ipureintro; trivial
    iframe Hshr; isplitl []
    · iapply (absProjShrOutputs_emp_of_noProjBorrows (γt := γt) (S_sym := S_sym') fun _ _ _ hm => by
        cases List.mem_append.mp hm with | inl h => obtain ⟨_, _, hc⟩ := List.mem_map.mp h; cases hc | inr h => obtain ⟨_, _, hc⟩ := List.mem_map.mp h; cases hc); ipureintro; trivial
    · simp [extraOutsEval, extraShrEval, A_pipe, ctx', joinNestedCtx]; ipureintro; trivial

private theorem llbc_eqUpToRegions_flatMut :
    ∀ t₁ t₂ : LLBC.Ty, LLBC.Ty.EqUpToRegions t₁ t₂ → t₁.flatMut = t₂.flatMut := fun t₁ t₂ h =>
  (@LLBC.Ty.rec
    (motive_1 := fun l₁ => ∀ l₂, LLBC.TyList.EqUpToRegions l₁ l₂ → l₁.flatMut = l₂.flatMut ∧ l₁.hasBorrows = l₂.hasBorrows)
    (motive_2 := fun s₁ => ∀ s₂, LLBC.AdtSpec.EqUpToRegions s₁ s₂ → s₁.flatMut = s₂.flatMut ∧ s₁.hasBorrows = s₂.hasBorrows)
    (motive_3 := fun t₁ => ∀ t₂, LLBC.Ty.EqUpToRegions t₁ t₂ → t₁.flatMut = t₂.flatMut ∧ t₁.hasBorrows = t₂.hasBorrows)
    (fun _ h => by cases h; exact ⟨rfl, rfl⟩)
    (fun _ _ ih₀ ih₁ _ h => by cases h with | cons ha hb => exact ⟨by simp [LLBC.TyList.flatMut, (ih₀ _ ha).1, (ih₁ _ hb).1], by simp [LLBC.TyList.hasBorrows, (ih₀ _ ha).2, (ih₁ _ hb).2]⟩)
    (fun _ _ _ _ _ rs _ iha _ hs => by
      cases hs with | @mk _ _ _ _ _ _ _ rs' _ hlen hargs =>
      have ha := iha _ hargs; simp only [LLBC.AdtSpec.flatMut_eq, LLBC.AdtSpec.hasBorrows_eq, LLBC.AdtSpec.flags, LLBC.AdtSpec.regionArgs, LLBC.AdtSpec.typeArgs]
      cases rs <;> cases rs' <;> simp at hlen ⊢ <;> simp [ha.1, ha.2])
    (fun _ h => by cases h; exact ⟨rfl, rfl⟩) (fun _ h => by cases h; exact ⟨rfl, rfl⟩) (fun _ h => by cases h; exact ⟨rfl, rfl⟩)
    (fun _ _ ih₀ ih₁ _ h => by cases h with | pair ha hb => exact ⟨by simp [LLBC.Ty.flatMut, (ih₀ _ ha).1, (ih₁ _ hb).1], by simp [LLBC.Ty.hasBorrows, (ih₀ _ ha).2, (ih₁ _ hb).2]⟩)
    (fun _ _ ih₀ ih₁ _ h => by cases h with | sum ha hb => exact ⟨by simp [LLBC.Ty.flatMut, (ih₀ _ ha).1, (ih₁ _ hb).1], by simp [LLBC.Ty.hasBorrows, (ih₀ _ ha).2, (ih₁ _ hb).2]⟩)
    (fun _ _ ih _ h => by cases h; exact ⟨by simp [LLBC.Ty.flatMut, (ih _ ‹_›).1], rfl⟩)
    (fun _ _ ih _ h => by cases h; exact ⟨by simp [LLBC.Ty.flatMut, (ih _ ‹_›).2], rfl⟩)
    (fun _ _ _ h => by cases h; exact ⟨rfl, rfl⟩)
    (fun _ ih _ h => by cases h with | unsafeCell ha => exact ⟨by simp [LLBC.Ty.flatMut, (ih _ ha).2], by simp [LLBC.Ty.hasBorrows, (ih _ ha).2]⟩)
    (fun _ ih _ h => by cases h with | adt hs => exact ih _ hs) t₁ t₂ h).1

private theorem eqUpToRegions_flatMut : ∀ {τ₁ τ₂ : Ty}, EqUpToRegions τ₁ τ₂ → τ₁.flatMut = τ₂.flatMut
  | .bool, .bool, _ | .int, .int, _ | .unit, .unit, _ | .rawPtr _, .rawPtr _, _ => rfl
  | .pair _ _, .pair _ _, .pair h₀ h₁ | .sum _ _, .sum _ _, .sum h₀ h₁ => by simp [Ty.flatMut, eqUpToRegions_flatMut h₀, eqUpToRegions_flatMut h₁]
  | .ref _ _, .ref _ _, h => by cases h; simp [Ty.flatMut, eqUpToRegions_flatMut ‹_›]
  | .refMut _ _, .refMut _ _, h => by cases h; simp [Ty.flatMut, eqUpToRegions_hasBorrows ‹_›]
  | .unsafeCell _, .unsafeCell _, .unsafeCell h => by simp [Ty.flatMut, eqUpToRegions_hasBorrows h]
  | .adt _, .adt _, .adt h => llbc_eqUpToRegions_flatMut (.adt _) (.adt _) (.adt h)

private theorem isNestedMutSlot_false_of_flatMut :
    ∀ {v : Val}, v.canMove = Bool.true → v.ty.flatMut = Bool.true → ∀ p ∈ activeBorrowMutTys v, isNestedMutSlot p.2 = Bool.false := by
  intro v; induction v with
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | symB _ _ | ignored _ =>
    intro hmv _ p hp; cases (show False from by first | simp [activeBorrowMutTys] at hp | simp [Val.canMove, Val.canTakeMutBor] at hmv)
  | loanShr ℓ₀ _ => intro hmv _ _ _; have h0 := (hasNoLoans_of_canMove hmv).1 ℓ₀; simp [Val.containsLoanShr] at h0
  | left _ _ ih | right _ _ ih => intro hmv hf p hp; simp only [Val.ty, Ty.flatMut, Bool.and_eq_true] at hf; exact ih hmv (by first | exact hf.1 | exact hf.2) p hp
  | pair _ _ ih₀ ih₁ =>
    intro hmv hf p hp; simp only [Val.canMove, Val.canTakeMutBor, Val.ty, Ty.flatMut, Bool.and_eq_true] at hmv hf
    exact (List.mem_append.mp (by simpa [activeBorrowMutTys] using hp)).elim (ih₀ hmv.1 hf.1 p) (ih₁ hmv.2 hf.2 p)
  | borrowMut ℓ w =>
    intro _ hf p hp; simp only [activeBorrowMutTys, List.mem_singleton] at hp; subst hp
    simp only [Val.ty, Ty.flatMut, Bool.not_eq_true'] at hf; simp only [isNestedMutSlot, hf, Bool.false_and]

private theorem joinNested_main_entry {γt : LLBC.ThreadId} {M : CoPset}
    {L' : Loan → LLBC.Loan} {S : ShrCtx} {S_sym' : SymCtx} {ρ' : SemEnv Eff}
    {ctx : NestedResCtx GF} {γ_sync : GName} {ℓ₀ ℓ_pp : Loan} {σ_pp : SymId} {τ_in : Ty}
    {id_outer id_pipe id_main : AbsId} {v₀ : Val} {As : List RegionAbs}
    {xs : List ShrOrigEntry} {u_llbc : LLBC.Val} {hv_bor : DataVal}
    (hne_om : id_outer ≠ id_main) (hne_pm : id_pipe ≠ id_main)
    (hflat : τ_in.flatMut = Bool.true) (hnr : τ_in.noRawPtrRegions = Bool.true)
    (hmove : v₀.canMove = Bool.true) (hnoSymB : v₀.hasNoSymB = Bool.true)
    (hmp : v₀.mutBorrowPayloadsPlain = Bool.true) (heq_ty : EqUpToRegions v₀.ty τ_in) (htoAbs : ToAbs v₀ As)
    (hS_pp : S_sym' σ_pp = some (.owned u_llbc (shrOfEntries xs))) (hm_sym : SymTyMatchesOwn τ_in u_llbc hv_bor)
    (htok_sym : SymShrTokMatch (shrOfEntries xs) (symShrLeaves τ_in u_llbc hv_bor)) (hbm : borrowMutLLBCMatch L' v₀ u_llbc)
    (hxs : ∀ p ∈ xs, L' p.1 = p.2.1 ∧ S p.1 = some (p.2.2.2.1, p.2.2.2.2))
    (hfb_isSome : ∀ ℓ, ((fracOfEntries xs) ℓ).isSome = v₀.containsBorrowShrRes ℓ) (hcount_le : ∀ ℓ, v₀.countBorrowMut ℓ ≤ 1)
    (hnoStaticTy : τ_in.containsRegion LLBCSharp.staticRegion = Bool.false) :
    let regs_in := τ_in.distinctRegions
    let ctx' := joinNestedCtx γ_sync ctx ℓ₀ ℓ_pp id_outer id_pipe id_main
    let A_main : RegionAbs :=
      { absId := id_main, regions := regs_in, vals := As.flatMap RegionAbs.vals,
        projs := As.flatMap RegionAbs.projs ++ regs_in.map (fun r => .projLoans σ_pp τ_in [r]),
        waitsOn := [id_pipe], edgeOutTys := [] }
    let backMain : BackClosure Eff := fun inVals =>
      let inTable := A_main.inSlotData.zip inVals
      let regVals := regs_in.filterMap fun r => match giveBackDataTy? [r] τ_in with
        | some dty => some (r, lookupSlotDataVal inTable (.symProj σ_pp [r], dty)) | none => none
      match collectHelperOutTable regVals v₀ τ_in with
      | some outTable => .ret (A_main.outSlotData.map (lookupSlotDataVal outTable)) | none => LeanDev.ITree.ITree.ub
    ρ'.getBack id_main = some backMain →
    ⊢@{IProp GF} OwnAbsEntryNested γt M L' S S_sym' ρ' ctx' FracMap.empty (fracOfEntries xs) A_main := by
  intro regs_in ctx' A_main backMain hget
  obtain ⟨hprojs_nil, hbr_eq, hls_eq, _, hloan_tys, hbor_tys, hbmd_eq⟩ := toAbs_of_canMove_hasNoSymB_props htoAbs hmove hnoSymB hmp
  have hprojs_main : A_main.projs = regs_in.map (fun r => .projLoans σ_pp τ_in [r]) := by simp [A_main, hprojs_nil]
  obtain ⟨hnd_reg, hmem_reg⟩ := distinctRegions_nodup_and_mem τ_in
  have hns : A_main.isStatic = Bool.false := by
    cases hs : A_main.isStatic
    · rfl
    · have hm := List.contains_iff_mem.mp (LLBCSharp.RegionAbs.contains_staticRegion_of_isStatic hs)
      rw [(Ty.mem_allRegions_iff_containsRegion LLBCSharp.staticRegion τ_in).mp ((hmem_reg LLBCSharp.staticRegion).mp hm)] at hnoStaticTy
      cases hnoStaticTy
  have hshr_bag : absProjShrInputs (GF := GF) γt S_sym' (regs_in.map fun r => .projLoans σ_pp τ_in [r]) ={M}=∗
      ∃ ls_out, ⌜ls_out.Nodup ∧ (∀ ℓ, ((fracOfEntries xs) ℓ).isSome = Bool.true → ℓ ∈ ls_out)⌝ ∗ shrTokBag γt L' S (fracOfEntries xs) ls_out := by
    iintro Hpsi; ihave Hreg := absProjShrInputs_projLoans_regions hS_pp regs_in $$ Hpsi
    ihave Hraw := projResShr_distinctRegions_to_symRawShrTokBag hnd_reg (fun r hr => (hmem_reg r).mpr hr) hm_sym htok_sym $$ Hreg
    icases symRawShrTokBag_to_shrTokBag (L := L') (S := S) hxs $$ Hraw with ⟨%ls_out, %hls, Hbag⟩
    imodintro; iexists ls_out; isplitl []; · ipureintro; exact hls
    · iexact Hbag
  dsimp only [OwnAbsEntryNested]; rw [hns]; simp only [Bool.false_eq_true, ↓reduceIte]; isplitl []
  · iapply TriplesAddrAgree.of_empty; rintro ℓ_s _ _ ⟨z, hz, hT⟩
    have hc : (As.flatMap RegionAbs.vals).any (Val.containsLoanShr ℓ_s) = Bool.true := List.any_eq_true.mpr ⟨z, hz, (valShrTriples_containsLoanShr hT).1⟩
    rw [hls_eq ℓ_s] at hc; cases hc
  iexists backMain, [], [], iprop(emp), iprop(emp), iprop(emp)
  isplitl []; · ipureintro; exact ⟨hget, (fun _ h => by simp [FracMap.empty] at h), (fun _ h => nomatch h), (fun _ h => nomatch h)⟩
  isplitl []; · simp [rawShrTokBag]; ipureintro; trivial
  isplitl []; · ipureintro; trivial
  isplitl []; · ipureintro; trivial
  isplitl []; · ipureintro; trivial
  dsimp only [InterpAbsNested]; isplitl []; · ipureintro; intro ℓ; rw [RegionAbs.containsTopBorrowShrRes_eq_containsBorrowShrRes_of_no_loanShr (fun ℓ' => by simpa [A_main, RegionAbs.containsLoanShr] using hls_eq ℓ'), hfb_isSome ℓ]; simp only [A_main, RegionAbs.containsBorrowShrRes]; exact (hbr_eq ℓ).symm
  isplit
  · iintro _ %ls_in _ _ _ _ Hpsi _ _ _; irevert Hpsi; rw [hprojs_main]; iintro Hpsi
    imod hshr_bag $$ Hpsi with ⟨%ls_out, %hls, Hbag⟩; imodintro; iexists ls_out; isplitl []; · ipureintro; exact hls
    iframe Hbag; isplitl []
    · iapply (absProjShrOutputs_emp_of_noProjBorrows (γt := γt) (S_sym := S_sym') fun _ _ _ hm => by obtain ⟨_, _, hc⟩ := List.mem_map.mp hm; cases hc); ipureintro; trivial
    isplitl []
    · iapply absPendingProjShrOutputs_emp_of_noPending
      · intro p hp; obtain ⟨_, _, rfl⟩ := List.mem_map.mp hp; rfl
      · ipureintro; trivial
    · simp [A_main, ctx', joinNestedCtx, hne_om.symm, hne_pm.symm, absChildOutShrOutputs, extraShrEval]; ipureintro; trivial
  · iintro %allIns %nestedIns %Φ_panic %Ψ %ls_in ⟨%hallLen, _⟩ Hwp Hmut Hpmut _ _ _ _ _ _ _ _ _ _ Hpsi
    have hloans_nil : ∀ v : Val, activeLoanMutTys v = [] → v.activeLoansMutData = [] ∧ v.activeLoansMutI = [] := by
      intro v hv; induction v with
      | lit _ | rawPtr _ _ _ | bot _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | symB _ _ | ignored _ => exact ⟨rfl, rfl⟩
      | loanMut _ _ => simp [activeLoanMutTys] at hv
      | loanShr _ _ ih | left _ _ ih | right _ _ ih | borrowMut _ _ ih => exact ih hv
      | pair _ _ iha ihb => simp only [activeLoanMutTys, List.append_eq_nil_iff] at hv; simp [Val.activeLoansMutData, Val.activeLoansMutI, (iha hv.1).1, (iha hv.1).2, (ihb hv.2).1, (ihb hv.2).2]
    have hlmd_nil : A_main.loansMutData = [] := by simp only [A_main, RegionAbs.loansMutData, List.flatMap_eq_nil_iff]; intro v hv; exact (hloans_nil v ((List.flatMap_eq_nil_iff.mp hloan_tys) v hv)).1
    have hlmi_nil : A_main.loansMutI = [] := by simp only [A_main, RegionAbs.loansMutI, List.flatMap_eq_nil_iff]; intro v hv; exact (hloans_nil v ((List.flatMap_eq_nil_iff.mp hloan_tys) v hv)).2
    have hnum_loans : A_main.numLoansMut = 0 := by simp [RegionAbs.numLoansMut, RegionAbs.numLoansMutI, hlmi_nil]
    have hin_eq : A_main.inSlotData = A_main.projLoansData := by simp [RegionAbs.inSlotData, hlmd_nil]
    have hppl_nil : A_main.pendingProjLoansData = [] := by rw [RegionAbs.pendingProjLoansData, hprojs_main, List.filterMap_map]; simp [Function.comp_def, AbsProj.pendingProjLoansSlotData?]
    have hallIn_eq : A_main.allInSlotData ctx'.edgeChildTys = A_main.projLoansData := by simp [RegionAbs.allInSlotData, hin_eq, A_main, RegionAbs.childOutSlotData, ctx', joinNestedCtx, hppl_nil]
    irevert Hpmut
    rw [show (allIns.drop A_main.numLoansMut).take A_main.projLoansData.length = allIns by rw [hallIn_eq] at hallLen; rw [hnum_loans, List.drop_zero, ← hallLen, List.take_length], hprojs_main]
    iintro Hpmut
    icases absProjMutInputs_projLoans_regions hS_pp hnd_reg $$ Hpmut with ⟨⟨%hnd_rv, %hsub_rv⟩, Hreg⟩
    icases projResMut_collectHelperOutTable _ hmove hmp heq_ty hflat hnr hm_sym hbm hnd_rv (fun r hr hg => hsub_rv r ((hmem_reg r).mpr hr) hg) $$ Hreg with ⟨%outTable, ⟨%hcol, %hk, %hlen⟩, Hout⟩
    have hinTable_eq : A_main.inSlotData.zip allIns = ((regs_in.map fun r => AbsProj.projLoans σ_pp τ_in [r]).filterMap AbsProj.projLoansSlotData?).zip allIns := by rw [hin_eq]; simp [RegionAbs.projLoansData, hprojs_main]
    have hnd_out : (outTable.map Prod.fst).Nodup := by
      rw [hk]; have hnd_b := activeBorrowsMutData_nodup_of_countBorrowMut_le_one hcount_le
      have hmap_nd : ∀ l : List (Loan × DataTy), (l.map Prod.fst).Nodup → (l.map fun p => (SlotKey.loan p.1, p.2)).Nodup := by
        intro l; induction l with | nil => intro _; exact List.nodup_nil | cons _ _ ih =>
          intro h; rw [List.map_cons, List.nodup_cons] at h ⊢; refine ⟨fun hm => h.1 ?_, ih h.2⟩
          obtain ⟨y, hy, hyx⟩ := List.mem_map.mp hm; injection hyx with h1 _; injection h1 with h2; exact h2 ▸ List.mem_map_of_mem hy
      exact hmap_nd v₀.activeBorrowsMutData hnd_b
    have hpbd_nil : A_main.projBorrowsData = [] := by rw [RegionAbs.projBorrowsData, hprojs_main, List.filterMap_map]; simp [Function.comp_def, AbsProj.projBorrowsSlotData?]
    have houtSlot_eq : A_main.outSlotData = v₀.activeBorrowsMutData.map (fun p => (SlotKey.loan p.1, p.2)) := by simp [A_main, RegionAbs.outSlotData, RegionAbs.borrowsMutData, hbmd_eq, hpbd_nil]
    have hback_eq : backMain allIns = .ret (outTable.map Prod.snd) := by dsimp only [backMain]; rw [hinTable_eq, hcol]; dsimp only; rw [houtSlot_eq, ← hk, map_lookupSlotDataVal_of_nodup hnd_out]
    irevert Hwp; rw [hback_eq]; dsimp only [LeanDev.ITree.Iris.wpMWithFail]; rw [LeanDev.ITree.Iris.wpWithFail_ret]; iintro Hwp; imod Hwp with HΨ; imod hshr_bag $$ Hpsi with ⟨%ls_out, %hls_out, Hbag⟩; imodintro
    have hppb_nil : A_main.pendingProjBorrowsData = [] := by rw [RegionAbs.pendingProjBorrowsData, hprojs_main, List.filterMap_map]; simp [Function.comp_def, AbsProj.pendingProjBorrowsSlotData?]
    have hallOut_eq : A_main.allOutSlotData = A_main.outSlotData := by simp [A_main, RegionAbs.allOutSlotData, hppb_nil]
    have hlen_aux : ∀ w : Val, w.canMove = Bool.true → w.activeBorrowsMutI.length = w.activeBorrowsMutData.length ∧ (activeBorrowMutTys w).length = w.activeBorrowsMutData.length := by
      intro w; induction w with
      | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | symB _ _ | ignored _ | borrowMut _ _ => intro _; exact ⟨rfl, rfl⟩
      | loanShr ℓ _ => intro hm; have h0 := (hasNoLoans_of_canMove hm).1 ℓ; simp [Val.containsLoanShr] at h0
      | left _ _ ih | right _ _ ih => intro hm; exact ih hm
      | pair _ _ iha ihb => intro hm; simp only [Val.canMove, Val.canTakeMutBor, Bool.and_eq_true] at hm; simp only [Val.activeBorrowsMutI, Val.activeBorrowsMutData, activeBorrowMutTys, List.length_append, (iha hm.1).1, (iha hm.1).2, (ihb hm.2).1, (ihb hm.2).2, _root_.true_and]
    have hlen_bt := (hlen_aux v₀ hmove).2
    have hlen_out : (outTable.map Prod.snd).length = A_main.allOutSlotData.length := by rw [List.length_map, ← hlen, hlen_bt, hallOut_eq, houtSlot_eq, List.length_map]
    iexists (outTable.map Prod.snd), ls_out; isplitl []; · ipureintro; exact ⟨by simp [A_main, NestedResCtx.childTys, ctx', joinNestedCtx, hne_om.symm, hne_pm.symm, hlen_out], hls_out⟩
    iframe HΨ
    have hnbm : A_main.numBorrowsMut = v₀.activeBorrowsMutData.length := by
      have hlen_no_shr : ∀ z : Val, (∀ ℓ, z.containsLoanShr ℓ = Bool.false) → z.activeBorrowsMutI.length = z.activeBorrowsMutData.length := by
        intro z hns; induction z with
        | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | symB _ _ | ignored _ | borrowMut _ _ => rfl
        | left _ _ ih | right _ _ ih => exact ih hns
        | loanShr ℓ _ => have hc := hns ℓ; simp [Val.containsLoanShr] at hc
        | pair _ _ iha ihb => simp only [Val.activeBorrowsMutI, Val.activeBorrowsMutData, List.length_append, iha (fun ℓ => by have hc := hns ℓ; simp [Val.containsLoanShr] at hc; exact hc.1), ihb (fun ℓ => by have hc := hns ℓ; simp [Val.containsLoanShr] at hc; exact hc.2)]
      simp only [A_main, RegionAbs.numBorrowsMut, RegionAbs.numBorrowsMutI, RegionAbs.borrowsMutI, List.length_flatMap]
      rw [List.map_congr_left (fun z hz => hlen_no_shr z fun ℓ => Bool.eq_false_iff.mpr fun hc => by have ha : (As.flatMap RegionAbs.vals).any (Val.containsLoanShr ℓ) = Bool.true := List.any_eq_true.mpr ⟨z, hz, hc⟩; rw [hls_eq ℓ] at ha; cases ha),
        ← List.length_flatMap (f := Val.activeBorrowsMutData), hbmd_eq]
    isplitl [Hout]
    · have hbm_tys : regionAbsBorrowMutTys A_main = activeBorrowMutTys v₀ := by simp only [A_main, regionAbsBorrowMutTys, hbor_tys]
      have htake_bm : ((outTable.map Prod.snd).take A_main.allOutSlotData.length).take A_main.numBorrowsMut = outTable.map Prod.snd := by
        rw [← hlen_out, List.take_length, hnbm, ← hlen_bt, hlen, ← List.length_map Prod.snd, List.take_length]
      rw [htake_bm, hbm_tys, absMutBorrowOutputsNested_eq_stage1a (fun p hp => isNestedMutSlot_false_of_flatMut hmove (eqUpToRegions_flatMut heq_ty ▸ hflat) p hp)]; iexact Hout
    isplitl []
    · have hnumOut_main : A_main.numOutSlots = v₀.activeBorrowsMutData.length := by rw [RegionAbs.numOutSlots, houtSlot_eq, List.length_map]
      rw [show (((outTable.map Prod.snd).take A_main.allOutSlotData.length).take A_main.numOutSlots).drop A_main.numBorrowsMut = [] by
        rw [← hlen_out, List.take_length, hnumOut_main, ← hlen_bt, hlen, ← List.length_map Prod.snd, List.take_length, hnbm, ← hlen_bt, hlen, ← List.length_map Prod.snd, List.drop_length],
        absProjMutOutputs_emp_of_noProjBorrows_proj (fun _ _ _ hm => by obtain ⟨_, _, hc⟩ := List.mem_map.mp hm; cases hc)]; ipureintro; trivial
    isplitl []
    · have hnumOut_main : A_main.numOutSlots = A_main.allOutSlotData.length := by rw [RegionAbs.numOutSlots, ← hallOut_eq]
      rw [show ((outTable.map Prod.snd).take A_main.allOutSlotData.length).drop A_main.numOutSlots = [] by
        rw [← hlen_out, List.take_length, hnumOut_main, ← hlen_out, List.drop_length]]
      iapply absPendingProjOutputs_emp_of_noPending
      · intro p hp; obtain ⟨_, _, rfl⟩ := List.mem_map.mp hp; rfl
      · ipureintro; trivial
    isplitl [Hmut]
    · irevert Hmut; rw [show regionAbsLoanMutTys A_main = [] by simp [A_main, regionAbsLoanMutTys, hloan_tys], hnum_loans, List.take_zero]
      cases nestedIns with | nil => dsimp only [absMutLoanInputsNested, absNestedLoanResiduals]; iintro _; ipureintro; trivial | cons _ _ => dsimp only [absMutLoanInputsNested]; iintro Hbot; iapply BI.false_elim; iexact Hbot
    isplitl []; · rw [show (outTable.map Prod.snd).drop A_main.allOutSlotData.length = [] by rw [← hlen_out, List.drop_length]]; simp [A_main, ctx', joinNestedCtx, hne_om.symm, hne_pm.symm, absChildOutOutputs]; ipureintro; trivial
    isplitl []; · simp [A_main, ctx', joinNestedCtx, hne_om.symm, hne_pm.symm, absChildOutShrOutputs]; ipureintro; trivial
    iframe Hbag; isplitl []
    · iapply (absProjShrOutputs_emp_of_noProjBorrows (γt := γt) (S_sym := S_sym') fun _ _ _ hm => by obtain ⟨_, _, hc⟩ := List.mem_map.mp hm; cases hc); ipureintro; trivial
    · simp [extraOutsEval, extraShrEval, A_main, ctx', joinNestedCtx]; ipureintro; trivial

/-! ## Section 3: Top-Level `StateRelITree.joinNestedMutBor` Soundness -/

private theorem readHoleStateData?_borrowMut {γt : LLBC.ThreadId} {L : Loan → LLBC.Loan} {S : ShrCtx} {Ω : State} {ρ : DataEnv}
    {h : Hole} {id : Ident} {ℓ₀ : Loan} {v₀ : Val} {fb fl : FracMap} {u_llbc : LLBC.Val} {hv_root hu : DataVal} {S_sym : SymCtx}
    (hna : h.insideAbs = Bool.false) (hr : h.root = .id id) (hlook : Ω.lookup h = some (.borrowMut ℓ₀ v₀))
    (hnoSymB : v₀.hasNoSymB = Bool.true) (hρ : ρ.lookup? (identKey id) = some hv_root) (hlk : dataValLookup? hv_root (holeToValHole h) = some hu) :
    OwnValLoanFrac (GF := GF) γt L S ρ fb fl (.borrowMut ℓ₀ v₀) u_llbc hu S_sym ⊢ ⌜readHoleStateData? Ω ρ h = some hu⌝ := by
  have heval_prev : evalHolePrevData? ρ h = some hu := by
    clear hlook hnoSymB; induction h generalizing hu with
    | id _ => dsimp only [Hole.root] at hr; cases hr; dsimp only [holeToValHole, dataValLookup?] at hlk; cases hlk; exact hρ
    | abs _ _ => simp [Hole.insideAbs] at hna
    | step h δ ih =>
      cases δ <;> simp only [Hole.insideAbs, Hole.root, holeToValHole, evalHolePrevData?, dataValLookup?] at hna hr hlk ⊢
      case borrowMut | loanShr => exact ih hna hr hlk
      case fst | snd | left | right =>
        cases hp : dataValLookup? hv_root (holeToValHole h) with
        | none => rw [hp] at hlk; cases hlk
        | some w => rw [ih hna hr hp]; rw [hp] at hlk; cases w <;> simp at hlk; subst hlk; rfl
  cases v₀ with
  | sym _ _ => dsimp only [OwnValLoanFrac]; iintro ⟨%v_in, _, %hρσ, _⟩; ipureintro; simp only [readHoleStateData?, hlook, Option.map_some, Val.stripLoans]; exact hρσ
  | symB _ _ => simp [Val.hasNoSymB] at hnoSymB
  | _ => iintro _; ipureintro; simpa [readHoleStateData?, hlook, Val.stripLoans] using heval_prev

private theorem fracOfEntries_isSome_of_mem :
    ∀ {xs : List ShrOrigEntry} {p : ShrOrigEntry}, p ∈ xs → ((fracOfEntries xs) p.1).isSome = Bool.true
  | [], _, hp => by cases hp
  | q :: rest, p, hp => by
    dsimp only [fracOfEntries]; rw [List.foldr_cons]; dsimp only [FracMap.add, FracMap.single]
    rcases List.mem_cons.mp hp with rfl | htl
    · simp only [beq_self_eq_true, ↓reduceIte]
      cases List.foldr (fun x acc => FracMap.add (FracMap.single x.1 x.2.2.1.toShrFrac) acc) FracMap.empty rest p.1 <;> rfl
    · have ih := fracOfEntries_isSome_of_mem htl; dsimp only [fracOfEntries] at ih
      cases hs : List.foldr (fun x acc => FracMap.add (FracMap.single x.1 x.2.2.1.toShrFrac) acc) FracMap.empty rest p.1
      · rw [hs] at ih; cases ih
      · dsimp only [optQpAdd]; cases (p.1 == q.1) <;> dsimp <;> rfl

private theorem val_containsLoan_of_containsBorrowShrRes :
    ∀ {z : Val} {ℓ : Loan}, z.containsBorrowShrRes ℓ = Bool.true → z.containsLoan ℓ = Bool.true
  | .borrowShr _ _, _, h | .borrowRes _ _, _, h => by simp only [Val.containsBorrowShrRes] at h; simp [Val.containsLoan, h]
  | .left _ _, _, h | .right _ _, _, h | .borrowMut _ _, _, h | .loanShr _ _, _, h => by
    simp only [Val.containsBorrowShrRes, Val.containsLoan, Bool.or_eq_true] at h ⊢
    first | exact val_containsLoan_of_containsBorrowShrRes h | exact .inr (val_containsLoan_of_containsBorrowShrRes h)
  | .pair _ _, _, h => by simp only [Val.containsBorrowShrRes, Val.containsLoan, Bool.or_eq_true] at h ⊢; exact h.imp val_containsLoan_of_containsBorrowShrRes val_containsLoan_of_containsBorrowShrRes

private theorem not_containsBorrowShrRes_of_freshLoan_local {Ω : State} {ℓ : Loan} (hf : Ω.FreshLoan ℓ) : ¬ Ω.containsBorrowShrRes ℓ := by
  rintro (⟨id, w, hg, hc⟩ | ⟨A, hA, hc⟩)
  · exact hf (.inl ⟨id, w, hg, val_containsLoan_of_containsBorrowShrRes hc⟩)
  · obtain ⟨w, hw, hcw⟩ := List.any_eq_true.mp hc
    exact hf (.inr ⟨A, hA, by simp only [RegionAbs.containsLoan, RegionAbs.containsValsLoan, Bool.or_eq_true, List.any_eq_true]; exact .inl ⟨w, hw, val_containsLoan_of_containsBorrowShrRes hcw⟩⟩)

private theorem borrowMutLLBCMatch_congr_loanMap {L L' : Loan → LLBC.Loan} :
    ∀ {v : Val} {u : LLBC.Val}, (∀ ℓ, v.containsBorrowMut ℓ = Bool.true → L' ℓ = L ℓ) → borrowMutLLBCMatch L v u → borrowMutLLBCMatch L' v u := by
  intro v; induction v with
  | lit _ | rawPtr _ _ _ | sym _ _ | borrowShr _ _ | symB _ _ | bot _ | loanMut _ _ | loanShr _ _ | borrowRes _ _ | ignored _ => intro u _ hm; cases u <;> exact hm
  | left _ _ ih | right _ _ ih => intro u hL hm; cases u <;> first | exact False.elim hm | exact ih hL hm
  | pair _ _ iha ihb => intro u hL hm; cases u <;> first | exact False.elim hm | exact ⟨iha (fun ℓ hc => hL ℓ (by simp [Val.containsBorrowMut, hc])) hm.1, ihb (fun ℓ hc => hL ℓ (by simp [Val.containsBorrowMut, hc])) hm.2⟩
  | borrowMut ℓ _ _ => intro u hL hm; cases u <;> first | exact False.elim hm | exact (hL ℓ (by simp [Val.containsBorrowMut])).trans hm

private theorem val_containsLoan_split_borrowMut_symB :
    ∀ {z w z' : Val} {vh : ValHole} {ℓ₀ ℓ_pp : Loan} {σ : SymId} {τ : Ty} {ℓ : Loan},
      z.lookup vh = some (.borrowMut ℓ₀ w) → z.update vh (.borrowMut ℓ_pp (.symB σ τ)) = some z' → z.containsLoan ℓ = Bool.true →
      z'.containsLoan ℓ = Bool.true ∨ ℓ = ℓ₀ ∨ w.containsLoan ℓ = Bool.true := by
  intro z; induction z with
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | symB _ _ | ignored _ =>
    intro _ _ vh _ _ _ _ _ hlk _ _; rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, _, rfl⟩
    · dsimp only [Val.lookup] at hlk; cases hlk
    · rw [Val.lookup_prepend] at hlk; cases δ₀ <;> cases hlk
  | left _ _ ih | right _ _ ih =>
    intro _ _ vh _ _ _ _ _ hlk hup hcl; rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, _, rfl⟩
    · cases hlk
    · rw [Val.lookup_prepend] at hlk; rw [Val.update_prepend] at hup; cases δ₀ <;> simp only [Val.lookup, Option.map_eq_some_iff] at hlk hup <;> try (cases hlk; done)
      obtain ⟨_, ha', rfl⟩ := hup; exact (ih hlk ha' hcl).imp_left (by simp [Val.containsLoan, ·])
  | loanShr _ _ ih =>
    intro _ _ vh _ _ _ _ _ hlk hup hcl; rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, _, rfl⟩
    · cases hlk
    · rw [Val.lookup_prepend] at hlk; rw [Val.update_prepend] at hup; cases δ₀ <;> simp only [Val.lookup, Option.map_eq_some_iff] at hlk hup <;> try (cases hlk; done)
      obtain ⟨_, ha', rfl⟩ := hup; simp only [Val.containsLoan, Bool.or_eq_true] at hcl
      exact hcl.elim (fun he => .inl (by simp [Val.containsLoan, he])) (fun ha => (ih hlk ha' ha).imp_left (by simp [Val.containsLoan, ·]))
  | borrowMut _ _ ih =>
    intro _ _ vh _ _ _ _ _ hlk hup hcl; rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, _, rfl⟩
    · simp only [Val.lookup, Option.some.injEq] at hlk; cases hlk; simp only [Val.containsLoan, Bool.or_eq_true, beq_iff_eq] at hcl; exact .inr hcl
    · rw [Val.lookup_prepend] at hlk; rw [Val.update_prepend] at hup; cases δ₀ <;> simp only [Val.lookup, Option.map_eq_some_iff] at hlk hup <;> try (cases hlk; done)
      obtain ⟨_, ha', rfl⟩ := hup; simp only [Val.containsLoan, Bool.or_eq_true] at hcl
      exact hcl.elim (fun he => .inl (by simp [Val.containsLoan, he])) (fun ha => (ih hlk ha' ha).imp_left (by simp [Val.containsLoan, ·]))
  | pair _ _ iha ihb =>
    intro _ _ vh _ _ _ _ _ hlk hup hcl; rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, _, rfl⟩
    · cases hlk
    · rw [Val.lookup_prepend] at hlk; rw [Val.update_prepend] at hup; simp only [Val.containsLoan, Bool.or_eq_true] at hcl
      cases δ₀ <;> simp only [Val.lookup, Option.map_eq_some_iff] at hlk hup <;> try (cases hlk; done)
      · obtain ⟨_, ha', rfl⟩ := hup; exact hcl.elim (fun ha => (iha hlk ha' ha).imp_left (by simp [Val.containsLoan, ·])) (fun hb => .inl (by simp [Val.containsLoan, hb]))
      · obtain ⟨_, hb', rfl⟩ := hup; exact hcl.elim (fun ha => .inl (by simp [Val.containsLoan, ha])) (fun hb => (ihb hlk hb' hb).imp_left (by simp [Val.containsLoan, ·]))

private theorem toAbs_containsLoan_of_canMove {v : Val} {Bs : List RegionAbs}
    (hto : ToAbs v Bs) (hm : v.canMove = Bool.true) (hmp : v.mutBorrowPayloadsPlain = Bool.true) :
    ∀ ℓ, v.containsLoan ℓ = Bool.true → (Bs.flatMap RegionAbs.vals).any (Val.containsLoan ℓ) = Bool.true := by
  have hno_cl : ∀ w : Val, w.hasNoLoansOrBorrows = Bool.true → ∀ ℓ, w.containsLoan ℓ = Bool.false := by
    intro w hw ℓ; induction w with
    | lit _ | rawPtr _ _ _ | bot _ | sym _ _ | symB _ _ | ignored _ => rfl
    | left _ _ ih | right _ _ ih => exact ih hw
    | pair _ _ iha ihb => simp only [Val.hasNoLoansOrBorrows, Bool.and_eq_true] at hw; simp [Val.containsLoan, iha hw.1, ihb hw.2]
    | loanMut _ _ | borrowMut _ _ | loanShr _ _ | borrowShr _ _ | borrowRes _ _ => simp [Val.hasNoLoansOrBorrows] at hw
  have hp_noloan : ∀ w : Val, w.isPlainVal = Bool.true → w.hasNoLoansOrBorrows = Bool.true := fun w hw =>
    Val.hasNoLoansOrBorrows_of_isPlainOrIgnored (by cases w <;> simp_all [Val.isPlainVal, Val.isPlainOrIgnored])
  induction hto with
  | empty hno => intro ℓ hc; rw [hno_cl _ hno ℓ] at hc; cases hc
  | plain _ _ hp => intro ℓ hc; rw [hno_cl _ (hp_noloan _ hp) ℓ] at hc; cases hc
  | sumLeft _ ih | sumRight _ ih => exact ih hm hmp
  | pair _ _ _ ihl ihr =>
    simp only [Val.canMove, Val.canTakeMutBor, Val.mutBorrowPayloadsPlain, Bool.and_eq_true] at hm hmp
    intro ℓ hc; simp only [Val.containsLoan, Bool.or_eq_true] at hc; simp only [List.flatMap_append, List.any_append, Bool.or_eq_true]
    exact hc.imp (ihl hm.1 hmp.1 ℓ) (ihr hm.2 hmp.2 ℓ)
  | sharedBorrow _ _ _ _ => intro ℓ hc; simp [Val.containsLoan] at hc ⊢; exact hc
  | sharedLoan _ _ _ _ | mutLoan _ _ _ _ => simp [Val.canMove, Val.canTakeMutBor] at hm
  | symB _ _ _ _ _ _ => intro ℓ hc; simp [Val.containsLoan] at hc
  | @mutBorrow ℓ' w _ _ _ _ _ _ _ _ _ =>
    intro ℓ hc; simp only [Val.containsLoan, Bool.or_eq_true] at hc; rcases hc with he | hw
    · simp [List.flatMap, Val.containsLoan, he]
    · rw [hno_cl _ (hp_noloan _ hmp) ℓ] at hw; cases hw

/-- Stage 1b `StateRelITree.joinNestedMutBor` soundness over `OwnStateNested`, allocating
    a fresh `GhostMap` token `γ_sync` (`|==>`) and splitting `Ω_l` at `h ↦ borrowMut ℓ₀ v₀`
    into `[A_outer, A_pipe, A_main]` under `ctx' = joinNestedCtx γ_sync ctx ...`. -/
theorem stateRel_joinNestedMutBor_sound {γt : LLBC.ThreadId} {M : CoPset} {R : Type}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx}
    {uMap : LLBCSharp.Unnamed → Option LLBC.Unnamed}
    {bMap : LLBCSharp.Var → Option PL.BlockId}
    {ctx : NestedResCtx GF}
    {fracsEnv loanFracsEnv : LLBCSharp.Ident → FracMap}
    {fracsAbsReq fracsAbsOut : AbsId → FracMap}
    {f_pool qTargets : FracMap} {ls_pool : List LLBCSharp.Loan}
    {L_ext : LLBCSharp.Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    {Ω_l Ω_mid : State} {ρ : SemEnv Eff} {h : Hole} {ℓ₀ ℓ_pp : Loan} {v₀ : Val}
    {σ_pp : SymId} {τ_in : Ty} {id_outer id_pipe id_main : AbsId}
    {regions_outer : List RegionVar} {As : List RegionAbs}
    {f_v : SemEnv Eff → LeanDev.ITree.ITree (LeanDev.ITree.BaseE ⊕ₑ Eff) DataVal}
    {k_r : ContITree Eff R} {Φ_fail : LeanDev.ITree.Iris.FailPost GF} {Φ : R → IProp GF}
    (hubm : Ω_l.UniqueBorrowMut) (hul : Ω_l.UniqueLoanShr) (hslt : Ω_l.SharedLoansTyped)
    (hclean : Ω_l.LoanShrClean) (henv_shr : Ω_l.EnvBorrowsHaveLoan)
    (hwf_wo : Ω_l.WaitsOnWF) (hwf_pp : Ω_l.PendingProjWF)
    (hctx : UniversalNestedCtxWF ctx)
    (hlook : Ω_l.lookup h = some (.borrowMut ℓ₀ v₀))
    (hbor : τ_in.hasBorrows = Bool.true) (hflat : τ_in.flatMut = Bool.true)
    (hnotInBor : h.insideBorrowedValue = Bool.false)
    (hnotInAbs : h.insideAbs = Bool.false)
    (hmutPlain : v₀.mutBorrowPayloadsPlain = Bool.true)
    (hfreshLoan : Ω_l.FreshLoan ℓ_pp) (hfreshSym : Ω_l.FreshSym σ_pp)
    (hupd : Ω_l.update h (.borrowMut ℓ_pp (.symB σ_pp τ_in)) = some Ω_mid)
    (htoAbs : ToAbs v₀ As)
    (he : HoleOrValITree (E := Eff) Ω_l h v₀ f_v)
    (hfreshOuter : Ω_mid.FreshAbsId id_outer) (hfreshPipe : Ω_mid.FreshAbsId id_pipe)
    (hfreshMain : Ω_mid.FreshAbsId id_main)
    (hne_op : id_outer ≠ id_pipe) (hne_om : id_outer ≠ id_main) (hne_pm : id_pipe ≠ id_main)
    (_hsize : v₀.sizeof = τ_in.sizeof)
    (hty : EqUpToRegions (stateValTy Ω_l v₀) τ_in)
    (huniq : h.UniqueAbsIn Ω_l)
    (_hnoRef : τ_in.noRefInRef = Bool.true)
    (hnoSymB : v₀.hasNoSymB = Bool.true)
    (_haddr : h.hasLLBCAddr = Bool.true)
    (hnr : τ_in.noRawPtrRegions = Bool.true)
    (hmove : v₀.canMove = Bool.true)
    (hnoStaticReg : regions_outer.contains LLBCSharp.staticRegion = Bool.false)
    (hnoStaticTy : τ_in.containsRegion LLBCSharp.staticRegion = Bool.false) :
    let A_outer : RegionAbs :=
      { absId := id_outer, regions := regions_outer,
        vals := [.borrowMut ℓ₀ (.ignored τ_in), .loanMut ℓ_pp τ_in], projs := [], waitsOn := [],
        edgeOutTys := [(id_pipe, [])] };
    let A_pipe : RegionAbs :=
      { absId := id_pipe, regions := τ_in.distinctRegions, vals := [],
        projs := τ_in.distinctRegions.map (fun r => .pendingProjLoans ℓ₀ τ_in [r]) ++
                 τ_in.distinctRegions.map (fun r => .pendingProjBorrows ℓ_pp τ_in [r]),
        waitsOn := [id_outer], edgeOutTys := [(id_main, [])] };
    let A_main : RegionAbs :=
      { absId := id_main, regions := τ_in.distinctRegions,
        vals := As.flatMap RegionAbs.vals,
        projs := As.flatMap RegionAbs.projs ++ τ_in.distinctRegions.map (fun r => .projLoans σ_pp τ_in [r]),
        waitsOn := [id_pipe], edgeOutTys := [] };
    let Ω_r := (((Ω_mid.pushAbs A_outer).pushAbs A_pipe).pushAbs A_main);
    OwnStateNested (GF := GF) γt M L S S_sym uMap bMap ctx fracsEnv loanFracsEnv
        fracsAbsReq fracsAbsOut f_pool qTargets ls_pool L_ext S_ext Ω_l ρ -∗
      LeanDev.ITree.Iris.wpMWithFail M Φ_fail
        (synthesizeJoinNestedMutBorITree ℓ₀ ℓ_pp σ_pp τ_in id_outer id_pipe id_main regions_outer v₀ As f_v k_r ρ) Φ ={M}=∗
      ∃ L' S_sym' ctx' ρ' fracsEnv' fracsAbsReq' fracsAbsOut' f_pool',
        ⌜Ω_r.WaitsOnWF ∧ Ω_r.PendingProjWF ∧
          UniversalNestedCtxWF ctx' ∧
          (∀ id, id ≠ id_outer → id ≠ id_pipe → id ≠ id_main →
            ctx'.consumers id = ctx.consumers id ∧
            ctx'.edgeChildTys id = ctx.edgeChildTys id ∧
            ctx'.remAbs id = ctx.remAbs id ∧
            ctx'.remAbsShr id = ctx.remAbsShr id) ∧
          (∀ id, (id = id_outer ∨ id = id_pipe ∨ id = id_main) →
            ctx'.childTys id = [] ∧
            (∀ cid outs, ctx'.remAbs id cid outs = iprop(emp)) ∧
            (∀ cid, ctx'.remAbsShr id cid = iprop(emp))) ∧
          (∀ B ∈ Ω_l.abs, ρ'.getBack B.absId = ρ.getBack B.absId) ∧
          (∀ σ, ¬ Ω_l.FreshSym σ → ρ'.vars.lookup? (.sym σ) = ρ.vars.lookup? (.sym σ) ∧ S_sym' σ = S_sym σ) ∧
          (∀ id', ρ'.vars.lookup? (identKey id') = ρ.vars.lookup? (identKey id')) ∧
          (∀ ℓ, ¬ Ω_l.FreshLoan ℓ → L' ℓ = L ℓ)⌝ ∗
        OwnStateNested (GF := GF) γt M L' S S_sym' uMap bMap ctx' fracsEnv' loanFracsEnv
          fracsAbsReq' fracsAbsOut' f_pool' qTargets ls_pool L_ext S_ext Ω_r ρ' ∗
        LeanDev.ITree.Iris.wpMWithFail M Φ_fail (k_r ρ') Φ := by
  intro A_outer A_pipe A_main Ω_r
  have heq_vty : EqUpToRegions v₀.ty τ_in := eqUpToRegions_eraseRegions_left_iff.mp hty
  obtain ⟨id_r, v_r, v_r', hr_eq, hget_r, hvl_r, hup_r, heq_mid⟩ :=
    state_update_nonAbs_spec hnotInAbs hlook hupd
  have habs_mid : Ω_mid.abs = Ω_l.abs := State.update_abs_eq_of_not_insideAbs hnotInAbs hupd
  have hwf_wo' : Ω_r.WaitsOnWF := StateRelITree.joinNestedMutBor_preserves_waitsOnWF
    (ℓ₀ := ℓ₀) (regions_outer := regions_outer) (vals_main := A_main.vals) (projs_main := A_main.projs)
    hupd hfreshOuter hfreshPipe hfreshMain hne_op hne_om hne_pm hwf_wo
  have hwf_pp' : Ω_r.PendingProjWF := StateRelITree.joinNestedMutBor_preserves_pendingProjWF
    (id_outer := id_outer) (id_pipe := id_pipe) (id_main := id_main) (regions_outer := regions_outer)
    hlook hbor hflat hnotInAbs hupd htoAbs huniq hwf_pp
  have hcount_le : ∀ ℓ, v₀.countBorrowMut ℓ ≤ 1 := fun ℓ =>
    Nat.le_trans (Nat.le_trans (by simp [Val.countBorrowMut]) (countBorrowMut_le_of_lookup hvl_r))
      ((hubm ℓ).1 id_r v_r hget_r)
  have hnotShr_vh : (holeToValHole h).insideSharedValue = Bool.false := by
    have hnb : ∀ h' : Hole, h'.insideBorrowedValue = Bool.false →
        (holeToValHole h').insideSharedValue = Bool.false := by
      intro h' hb'
      induction h' with
      | id _ | abs _ _ => rfl
      | step h'' δ'' ih' =>
        simp only [Hole.insideBorrowedValue, Bool.or_eq_false_iff] at hb'
        cases δ'' <;> simp [holeToValHole, ValHole.insideSharedValue, ValStep.isBorrowed,
          ValStep.isShared, ih' hb'.2] at hb' ⊢
    exact hnb h hnotInBor
  have hnot_fresh_loan : ∀ ℓ, ¬ Ω_l.FreshLoan ℓ → ℓ ≠ ℓ_pp := fun ℓ hnf he => hnf (he ▸ hfreshLoan)
  have hnot_fresh_sym : ∀ σ, ¬ Ω_l.FreshSym σ → σ ≠ σ_pp := fun σ hnf he => hnf (he ▸ hfreshSym)
  have hnot_fresh_abs : ∀ B ∈ Ω_l.abs,
      B.absId ≠ id_outer ∧ B.absId ≠ id_pipe ∧ B.absId ≠ id_main := fun B hB =>
    ⟨fun h => hfreshOuter ⟨B, habs_mid ▸ hB, h⟩,
     fun h => hfreshPipe ⟨B, habs_mid ▸ hB, h⟩,
     fun h => hfreshMain ⟨B, habs_mid ▸ hB, h⟩⟩
  have hto_props := toAbs_of_canMove_hasNoSymB_props htoAbs hmove hnoSymB hmutPlain
  have hno_abs_symBs : A_main.vals.flatMap valAllSymBs = [] := by
    have hto_sym : ∀ {v : Val} {Bs : List RegionAbs}, ToAbs v Bs → ∀ B ∈ Bs, ∀ w ∈ B.vals, ∀ s ∈ valAllSymBs w, s ∈ valAllSymBs v := by
      intro v Bs hto; induction hto with
      | empty _ => intro _ hB; cases hB
      | plain _ _ _ _ | sharedBorrow _ _ _ _ _ | sharedLoan _ _ _ _ _ | mutLoan _ _ _ _ _ =>
        intro _ hB _ hw _ hs; simp only [List.mem_singleton] at hB; subst hB; simp only [List.mem_singleton] at hw; subst hw; exact hs
      | sumLeft _ ih | sumRight _ ih => intro B hB w hw s hs; exact ih B hB w hw s hs
      | pair _ _ _ ihl ihr => intro B hB w hw s hs; exact (List.mem_append.mp hB).elim (fun hl => List.mem_append_left _ (ihl B hl w hw s hs)) (fun hr => List.mem_append_right _ (ihr B hr w hw s hs))
      | mutBorrow _ _ _ _ _ _ _ _ ih =>
        intro _ hB w hw s hs; simp only [List.mem_singleton] at hB; subst hB
        rcases List.mem_cons.mp hw with rfl | h_rest; · cases hs
        · obtain ⟨C, hC, hwC⟩ := List.mem_flatMap.mp h_rest; exact ih C hC w hwC s hs
      | symB _ _ _ _ _ _ _ _ => intro _ hB _ hw; simp only [List.mem_singleton] at hB; subst hB; cases hw
    exact List.flatMap_eq_nil_iff.mpr fun w hw => List.eq_nil_iff_forall_not_mem.mpr fun s hs => by
      obtain ⟨B, hB, hwB⟩ := List.mem_flatMap.mp hw
      have hmem := hto_sym htoAbs B hB w hwB s hs; rw [valAllSymBs_eq_nil_of_hasNoSymB hnoSymB] at hmem; cases hmem
  iintro Hst Hwp
  icases OwnStateNested.extract_pure $$ Hst with
    ⟨⟨%hnd, %hsb_nd, %hsb_some, %hproj_some, %hls, %hcov, %hpool_res, %hshr_e, %hshr_a,
      %hqt, %hS, %hval, %hagree, %hL_ext, %hS_ext, %hperEdge⟩, Hst⟩
  unfold OwnStateNested; icases Hst with ⟨%edges, ⟨_, %hedges⟩, Henv, Habs, Hpool, Hsb⟩
  icases (BI.BigSepM.bigSepM_delete (M := LLBCSharp.StateF) hget_r).1 $$ Henv with ⟨Hid_r, Henv_rest⟩
  icases OwnIdEntry.lookup_acc_sym hvl_r hnotShr_vh $$ Hid_r with
    ⟨%v_llbc, %hv, %u_llbc, %hu, %fb_u, %fb_ctx, %fl_u, %fl_ctx, %loc?,
      ⟨%hloc_eq, _, %hρ_r, %hvl_llbc, %hhl_dv, %hfb_split, %hfl_split, %hno_loc⟩, Hpt, Hu, Hclose_id⟩
  have hρ_id : ρ.vars.lookup? (identKey id_r) = some hv := hρ_r (by
    cases hvr_bot : v_r <;> try rfl
    exfalso; rw [hvr_bot] at hvl_r; rcases Hole.ValHole.cases_head (holeToValHole h) with he_vh | ⟨δ, _, hdv⟩
    · rw [he_vh] at hvl_r; cases hvl_r
    · rw [hdv, Val.lookup_prepend] at hvl_r; cases δ <;> cases hvl_r)
  have hloc_not_none : loc? = none → False := fun hn => by
    have hb := hno_loc hn; rw [valHasNoBorrowMutAndLoans_false_of_lookup_borrowMut hvl_r] at hb; cases hb
  ihave %hread_hu := readHoleStateData?_borrowMut hnotInAbs hr_eq hlook hnoSymB hρ_id hhl_dv $$ Hu
  dsimp only [OwnValLoanFrac]; icases Hu with ⟨%v_in_llbc, %hu_eq, Hvin⟩
  ihave %hfb_bor := ownValLoanFrac_bor_isSome_eq_containsBorrowShrRes hmove hnoSymB $$ Hvin
  have hshr_prem : ∀ ℓ, v₀.containsBorrowShrRes ℓ = Bool.true →
      ∃ w_shr τ_ref u_pl hv_s, w_shr.canTakeImmBor = Bool.true ∧ EqUpToRegions w_shr.ty τ_ref ∧
        v₀.badBorrowShrResTy ℓ τ_ref = 0 ∧ S ℓ = some (u_pl, hv_s) ∧ u_pl.hasNoLoanShr = Bool.true ∧
        ValMatchesLLBCShr L S ρ.vars w_shr u_pl hv_s S_sym := fun ℓ hc => by
    have hcl_shr := henv_shr id_r v_r ℓ hget_r (val_containsBorrowShrRes_of_lookup hvl_r (by simp [Val.containsBorrowShrRes, hc]))
    obtain ⟨w_shr, hfind_w⟩ := State.exists_findSharedLoanVal?_of_containsLoanShr (hul ℓ) hcl_shr
    obtain ⟨u_pl, hv_s, hS_l, hno_pl, hmatch_w⟩ := hval ℓ w_shr hfind_w; obtain ⟨τ_ref, hz_loan, hz_bor⟩ := hslt ℓ
    have hfs_lookup : ∀ {z w : Val}, z.findSharedLoan? ℓ = some w → ∃ vh, z.lookup vh = some (.loanShr ℓ w) := by
      intro z; induction z with
      | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | symB _ _ | ignored _ => intro _ hf; cases hf
      | left _ _ ih => intro _ hf; obtain ⟨vh, hlk⟩ := ih hf; exact ⟨Hole.ValHole.prepend .left vh, by rw [Val.lookup_prepend]; exact hlk⟩
      | right _ _ ih => intro _ hf; obtain ⟨vh, hlk⟩ := ih hf; exact ⟨Hole.ValHole.prepend .right vh, by rw [Val.lookup_prepend]; exact hlk⟩
      | borrowMut _ _ ih => intro _ hf; obtain ⟨vh, hlk⟩ := ih hf; exact ⟨Hole.ValHole.prepend .borrowMut vh, by rw [Val.lookup_prepend]; exact hlk⟩
      | pair a b iha ihb =>
        intro _ hf; simp only [Val.findSharedLoan?] at hf; cases ha : a.findSharedLoan? ℓ with
        | some _ => rw [ha] at hf; cases hf; obtain ⟨vh, hlk⟩ := iha ha; exact ⟨Hole.ValHole.prepend .fst vh, by rw [Val.lookup_prepend]; exact hlk⟩
        | none => rw [ha] at hf; obtain ⟨vh, hlk⟩ := ihb hf; exact ⟨Hole.ValHole.prepend .snd vh, by rw [Val.lookup_prepend]; exact hlk⟩
      | loanShr ℓ' _ ih =>
        intro _ hf; dsimp only [Val.findSharedLoan?] at hf; by_cases heq : ℓ' = ℓ
        · subst heq; simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hf; subst hf; exact ⟨.here, rfl⟩
        · simp only [beq_false_of_ne heq, Bool.false_eq_true, ↓reduceIte] at hf; obtain ⟨vh, hlk⟩ := ih hf; exact ⟨Hole.ValHole.prepend .loanShr vh, by rw [Val.lookup_prepend]; exact hlk⟩
    have hhole_app_absId : ∀ (h₀ : Hole) (vh : ValHole), (h₀.append vh).absId? = h₀.absId? := by intro h₀ vh; induction vh with | here => rfl | step _ _ ih => simp [Hole.append, Hole.absId?, ih]
    have hloan_hole : ∃ h_s, h_s.UniqueAbsIn Ω_l ∧ Ω_l.lookup h_s = some (.loanShr ℓ w_shr) := by
      rcases (State.findSharedLoanVal?_eq_some_iff (hul ℓ)).mp hfind_w with ⟨id_s, z_s, hid_s, hz_s⟩ | ⟨B, hB, z_s, hz_mem, hz_s⟩
      · obtain ⟨vh_s, hlk_s⟩ := hfs_lookup hz_s
        exact ⟨(Hole.ofRoot (.id id_s)).append vh_s, by simp [Hole.UniqueAbsIn, hhole_app_absId, Hole.ofRoot, Hole.absId?], by rw [State.lookup_append (by simpa [Hole.ofRoot, State.lookup] using hid_s)]; exact hlk_s⟩
      · obtain ⟨idx_B, hidx_lt, hidx_eq⟩ := List.mem_iff_getElem.mp hz_mem; obtain ⟨vh_s, hlk_s⟩ := hfs_lookup hz_s
        have hfindB : Ω_l.findAbs? B.absId = some B := by
          have hall := hnd; dsimp only [State.findAbs?]; generalize Ω_l.abs = Bs at hall hB ⊢
          induction Bs with | nil => cases hB | cons C Cs ihB =>
            rw [List.map_cons, List.nodup_cons] at hall; dsimp only [List.find?]
            rcases List.mem_cons.mp hB with rfl | htl; · simp
            · rw [beq_false_of_ne (fun heq => hall.1 (by rw [heq]; exact List.mem_map_of_mem htl))]; exact ihB hall.2 htl
        exact ⟨(Hole.abs B.absId idx_B).append vh_s, by simpa [Hole.UniqueAbsIn, hhole_app_absId, Hole.absId?] using State.AllUniqueAbs.uniqueAbsAt hnd B.absId,
          by rw [State.lookup_append (by simp [State.lookup, hfindB, List.getElem?_eq_getElem hidx_lt]; rw [hidx_eq])]; exact hlk_s⟩
    obtain ⟨h_s, huniq_s, hlk_s⟩ := hloan_hole
    have hclean_s := lookup_badLoanShrClean_zero hclean hlk_s huniq_s; simp only [Val.badLoanShrClean] at hclean_s
    exact ⟨w_shr, τ_ref, u_pl, hv_s, Val.badInShared_eq_zero_iff_canTakeImmBor.mp (Nat.eq_zero_of_add_eq_zero_right hclean_s),
      eqUpToRegions_of_isZeroOf_badLoanShrTy hz_loan huniq_s hlk_s, Classical.byContradiction fun hnz =>
        IsZeroOf.not_of_lookup_pos (valHoleAdditive_badBorrowShrResTy ℓ τ_ref) hlook huniq (by have := Nat.pos_of_ne_zero hnz; dsimp only [Val.badBorrowShrResTy]; omega) hz_bor,
      hS_l, hno_pl, hmatch_w⟩
  icases toSymbolicWithBorrows_prep hmove hnoSymB hmutPlain hflat hnr _hnoRef heq_vty hshr_prem $$ Hvin with
    ⟨%xs, ⟨%hm_u, %htok_u, %hsz_u, %hfb_u, %hfl_u, %hbm_u, %hxs⟩, Hbag⟩
  imod (Iris.ghost_map_alloc_empty (K := RtLoc) (V := LLBC.Val) (H := RtStateF)) with ⟨%γ_sync, Hauth⟩
  let L' : LLBCSharp.Loan → LLBC.Loan := fun ℓ => if ℓ == ℓ_pp then L ℓ₀ else L ℓ
  let f_pool' : FracMap := fun ℓ => if ℓ == ℓ_pp then none else f_pool ℓ
  let S_sym' : SymCtx := S_sym.put σ_pp (.owned v_in_llbc (shrOfEntries xs))
  let ctx' : NestedResCtx GF := joinNestedCtx γ_sync ctx ℓ₀ ℓ_pp id_outer id_pipe id_main
  let fracsEnv' : Ident → FracMap := fun id' => if id' == id_r then fb_ctx else fracsEnv id'
  let fracsAbsReq' : AbsId → FracMap := fun a => if a == id_outer || a == id_pipe || a == id_main then FracMap.empty else fracsAbsReq a
  let fracsAbsOut' : AbsId → FracMap := fun a => if a == id_main then fb_u else if a == id_outer || a == id_pipe then FracMap.empty else fracsAbsOut a
  have hS_pp : S_sym' σ_pp = some (.owned v_in_llbc (shrOfEntries xs)) := SymCtx.put_self ..
  have hS_sym'_ne : ∀ σ, σ ≠ σ_pp → S_sym' σ = S_sym σ := fun σ hne => SymCtx.put_ne S_sym hne _
  have hL'_ne : ∀ ℓ, ℓ ≠ ℓ_pp → L' ℓ = L ℓ := fun ℓ hne => by dsimp only [L']; rw [beq_false_of_ne hne]; rfl
  have hL'_pp : L' ℓ_pp = L ℓ₀ := by simp [L']
  have hfb_isSome : ∀ ℓ, ((fracOfEntries xs) ℓ).isSome = v₀.containsBorrowShrRes ℓ := fun ℓ => by rw [← hfb_bor ℓ, hfb_u]
  have hxs' : ∀ p ∈ xs, L' p.1 = p.2.1 ∧ S p.1 = some (p.2.2.2.1, p.2.2.2.2) := fun p hp => by
    have h0 := hxs p hp; have hsm := fracOfEntries_isSome_of_mem hp; rw [hfb_isSome p.1] at hsm
    have hne := hnot_fresh_loan p.1 fun hf => not_containsBorrowShrRes_of_freshLoan_local hf
      (.inl ⟨id_r, v_r, hget_r, val_containsBorrowShrRes_of_lookup (ℓ := p.1) hvl_r (by simp [Val.containsBorrowShrRes, hsm])⟩)
    exact ⟨(hL'_ne p.1 hne).trans h0.1, h0.2⟩
  have hbm_vr : ∀ {z u : Val} {vh : ValHole} {ℓ : Loan}, z.lookup vh = some u → u.containsBorrowMut ℓ = Bool.true → z.containsBorrowMut ℓ = Bool.true := by
    intro z; induction z with
    | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | symB _ _ | ignored _ =>
      intro _ vh _ hlk hc; rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, _, rfl⟩
      · cases hlk; simp [Val.containsBorrowMut] at hc
      · rw [Val.lookup_prepend] at hlk; cases δ <;> cases hlk
    | left _ _ ih | right _ _ ih | loanShr _ _ ih =>
      intro _ vh _ hlk hc; rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, _, rfl⟩
      · cases hlk; exact hc
      · rw [Val.lookup_prepend] at hlk; cases δ <;> simp only [Val.lookup, Option.bind_none, Option.bind_some] at hlk <;> first | (cases hlk; done) | exact ih hlk hc
    | borrowMut _ _ ih =>
      intro _ vh _ hlk hc; rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, _, rfl⟩
      · cases hlk; exact hc
      · rw [Val.lookup_prepend] at hlk; cases δ <;> simp only [Val.lookup, Option.bind_none, Option.bind_some] at hlk <;> first | (cases hlk; done) | simp [Val.containsBorrowMut, ih hlk hc]
    | pair _ _ iha ihb =>
      intro _ vh _ hlk hc; rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, _, rfl⟩
      · cases hlk; exact hc
      · rw [Val.lookup_prepend] at hlk; cases δ <;> simp only [Val.lookup, Option.bind_none, Option.bind_some] at hlk <;> try (cases hlk; done)
        · simp [Val.containsBorrowMut, iha hlk hc]
        · simp [Val.containsBorrowMut, ihb hlk hc]
  have hcl_of_bm : ∀ {z : Val} {ℓ : Loan}, z.containsBorrowMut ℓ = Bool.true → z.containsLoan ℓ = Bool.true := by
    intro z ℓ hz; induction z with
    | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | symB _ _ | ignored _ => simp [Val.containsBorrowMut] at hz
    | left _ _ ih | right _ _ ih => exact ih hz
    | loanShr _ _ ih => simp [Val.containsLoan, ih hz]
    | borrowMut _ _ ih => simp only [Val.containsBorrowMut, Bool.or_eq_true] at hz; simp only [Val.containsLoan, Bool.or_eq_true]; exact hz.imp_right ih
    | pair _ _ iha ihb => simp only [Val.containsBorrowMut, Bool.or_eq_true] at hz; simp only [Val.containsLoan, Bool.or_eq_true]; exact hz.imp iha ihb
  have hbm' : borrowMutLLBCMatch L' v₀ v_in_llbc := by
    refine borrowMutLLBCMatch_congr_loanMap (fun ℓ hc => hL'_ne ℓ (hnot_fresh_loan ℓ fun hf => ?_)) hbm_u
    exact hf (.inl ⟨id_r, v_r, hget_r, hcl_of_bm (hbm_vr (ℓ := ℓ) hvl_r (by simp [Val.containsBorrowMut, hc]))⟩)
  let backOuter : BackClosure Eff := fun inVals => .ret inVals
  let regs_in := τ_in.distinctRegions
  let backPipe : BackClosure Eff := fun inVals =>
    let inTable := A_pipe.pendingProjLoansData.zip inVals
    .ret (regs_in.filterMap fun r => (giveBackDataTy? [r] τ_in).map fun dty => lookupSlotDataVal inTable (.pending ℓ₀ [r], dty))
  let backMain : BackClosure Eff := fun inVals =>
    let inTable := A_main.inSlotData.zip inVals
    let regVals := regs_in.filterMap fun r => match giveBackDataTy? [r] τ_in with
      | some dty => some (r, lookupSlotDataVal inTable (.symProj σ_pp [r], dty)) | none => none
    match collectHelperOutTable regVals v₀ τ_in with
    | some outTable => LeanDev.ITree.ITree.ret (A_main.outSlotData.map (lookupSlotDataVal outTable))
    | none => LeanDev.ITree.ITree.ub
  let ρ' := (((ρ.setVar (.sym σ_pp) hu).setBack id_outer backOuter).setBack id_pipe backPipe).setBack id_main backMain
  have hρ'_id : ∀ id', ρ'.vars.lookup? (identKey id') = ρ.vars.lookup? (identKey id') := fun id' => by
    cases id' <;> simp [ρ', SemEnv.setVar, SemEnv.setBack, DataEnv.lookup?_set]
  have hρ'_sym_ne : ∀ σ, σ ≠ σ_pp → ρ'.vars.lookup? (.sym σ) = ρ.vars.lookup? (.sym σ) := fun σ hne => by
    simp [ρ', SemEnv.setVar, SemEnv.setBack, DataEnv.lookup?_set, hne]
  have hρ'_σ : ρ'.vars.lookup? (.sym σ_pp) = some hu := by simp [ρ', SemEnv.setVar, SemEnv.setBack, DataEnv.lookup?_set]
  have hρ'_back : ∀ B ∈ Ω_l.abs, ρ'.getBack B.absId = ρ.getBack B.absId := fun B hB => by
    obtain ⟨h1, h2, h3⟩ := hnot_fresh_abs B hB; simp [ρ', SemEnv.setVar, SemEnv.setBack, SemEnv.getBack, h1, h2, h3]
  have hget_outer : ρ'.getBack id_outer = some backOuter := by simp [ρ', SemEnv.setVar, SemEnv.setBack, SemEnv.getBack, hne_om, hne_op]
  have hget_pipe : ρ'.getBack id_pipe = some backPipe := by simp [ρ', SemEnv.setVar, SemEnv.setBack, SemEnv.getBack, hne_pm]
  have hget_main : ρ'.getBack id_main = some backMain := by simp [ρ', SemEnv.setVar, SemEnv.setBack, SemEnv.getBack]
  have hhole_ne : (holeToITreeState (E := Eff) Ω_l h).isSome = Bool.true := by
    obtain ⟨_, hf_h⟩ := holeToITreeState_ne_none_of_canMove (E := Eff) hnotInAbs hlook hmove (by simpa [Val.hasNoSymB] using hnoSymB)
    simp [hf_h]
  have hf_ret : f_v ρ = LeanDev.ITree.ITree.ret hu := HoleOrValITree_eq_ret he (by
    cases hft : holeToITreeState (E := Eff) Ω_l h with | none => rw [hft] at hhole_ne; cases hhole_ne | some _ => exact hread_hu)
  have h_syn_eq : synthesizeJoinNestedMutBorITree ℓ₀ ℓ_pp σ_pp τ_in id_outer id_pipe id_main regions_outer v₀ As f_v k_r ρ = k_r ρ' := by
    dsimp only [synthesizeJoinNestedMutBorITree, Bind.bind, Monad.toBind]; rw [hf_ret, LeanDev.ITree.bind_ret]; rfl
  irevert Hwp; rw [h_syn_eq]; iintro Hwp
  have h_env_set : Ω_r.env = Iris.Std.PartialMap.insert (M := LLBCSharp.StateF) Ω_l.env id_r v_r' := by
    change Ω_mid.env = _; rw [heq_mid]; rfl
  have hget_r' : Ω_r id_r = some v_r' := by change Ω_mid id_r = some v_r'; rw [heq_mid, LLBCSharp.State.set_self]
  have h_abs_r : Ω_r.abs = Ω_l.abs ++ [A_outer, A_pipe, A_main] := by simp [Ω_r, State.pushAbs, habs_mid, List.append_assoc]
  have h_abs_mem : ∀ {B}, B ∈ Ω_r.abs ↔ B ∈ Ω_l.abs ∨ B = A_outer ∨ B = A_pipe ∨ B = A_main := fun {B} => by
    rw [h_abs_r, List.mem_append]; simp [List.mem_cons]
  have h_env_dom : ∀ {id' u'}, id' ≠ id_r → (Ω_r id' = some u' ↔ Ω_l id' = some u') := fun {id' u'} hne => by
    change Ω_mid id' = some u' ↔ _; rw [heq_mid, LLBCSharp.State.set_apply]; simp [hne]
  have hvr_syms : ∀ σ, v_r.containsSym σ = Bool.true → ρ'.vars.lookup? (.sym σ) = ρ.vars.lookup? (.sym σ) ∧ S_sym' σ = S_sym σ := fun σ hc => by
    have hne := hnot_fresh_sym σ fun hf => hf (.inl ⟨id_r, v_r, hget_r, hc⟩); exact ⟨hρ'_sym_ne σ hne, hS_sym'_ne σ hne⟩
  have hvr_loans : ∀ ℓ, v_r.containsLoan ℓ = Bool.true → L' ℓ = L ℓ := fun ℓ hc =>
    hL'_ne ℓ (hnot_fresh_loan ℓ fun hf => hf (.inl ⟨id_r, v_r, hget_r, hc⟩))
  ihave hsymB_entry : OwnValLoanFrac (GF := GF) γt L' S ρ'.vars FracMap.empty FracMap.empty
      (.borrowMut ℓ_pp (.symB σ_pp τ_in)) u_llbc hu S_sym' $$ []
  · dsimp only [OwnValLoanFrac]; iexists v_in_llbc
    isplitl []; · ipureintro; rw [hu_eq, hL'_pp]
    · iexists (shrOfEntries xs); ipureintro; exact ⟨hρ'_σ, hS_pp, hm_u, htok_u, hsz_u, rfl, rfl⟩
  icases Hclose_id $$ %L' %S %ρ'.vars %S_sym' %(.borrowMut ℓ_pp (.symB σ_pp τ_in)) %u_llbc %hu
    %FracMap.empty %FracMap.empty %v_r'
    %⟨hup_r, hvr_loans, fun _ _ => rfl, fun s hs => (hvr_syms s hs).1, fun s hs => (hvr_syms s hs).2,
      fun hn => False.elim (hloc_not_none hn)⟩
    hsymB_entry with ⟨%v_llbc', %hv', ⟨%hup_llbc', %hup_dv'⟩, Hmk_id⟩
  have hv_llbc_eq : v_llbc' = v_llbc := by have hself := LLBC.Val.update_self_of_lookup hvl_llbc; rw [hself] at hup_llbc'; cases hup_llbc'; rfl
  have hhv_eq : hv' = hv := by have hself := dataValUpdate?_self hv (holeToValHole h) hhl_dv; rw [hself] at hup_dv'; cases hup_dv'; rfl
  subst hv_llbc_eq hhv_eq
  have hfl_ctx_eq : fl_ctx = loanFracsEnv id_r := by rw [hfl_split, hfl_u, FracMap.empty_add]
  ihave Hid_r'' : OwnIdEntry (GF := GF) γt L' S S_sym' ρ'.vars uMap bMap fracsEnv' loanFracsEnv id_r v_r' $$ [Hpt Hmk_id]
  · iapply (OwnIdEntry.congr_frac (fracs := fun id' => if id' == id_r then FracMap.add FracMap.empty fb_ctx else fracsEnv id')
      (fracs' := fracsEnv') (loanFracs := fun id' => if id' == id_r then FracMap.add FracMap.empty fl_ctx else loanFracsEnv id')
      (loanFracs' := loanFracsEnv) (by simp [fracsEnv']) (by simp [hfl_ctx_eq]))
    ihave Hres := Hmk_id $$ Hpt; iapply Hres; ipureintro; intro _; exact (hρ'_id id_r).trans hρ_id
  ihave Henv_new : ([∗map] id ↦ w ∈ Ω_r.env,
      OwnIdEntry (GF := GF) γt L' S S_sym' ρ'.vars uMap bMap fracsEnv' loanFracsEnv id w) $$ [Hid_r'' Henv_rest]
  · rw [h_env_set]; iapply (BI.BigSepM.bigSepM_insert_delete (M := LLBCSharp.StateF)).2
    isplitl [Hid_r'']; · iexact Hid_r''
    · have hmono : ∀ {id' u'}, Iris.Std.PartialMap.get? (M := LLBCSharp.StateF) (Iris.Std.PartialMap.delete (M := LLBCSharp.StateF) Ω_l.env id_r) id' = some u' →
          OwnIdEntry (GF := GF) γt L S S_sym ρ.vars uMap bMap fracsEnv loanFracsEnv id' u' ⊢
            OwnIdEntry (GF := GF) γt L' S S_sym' ρ'.vars uMap bMap fracsEnv' loanFracsEnv id' u' := by
        intro id' u' hdel; rw [Iris.Std.LawfulPartialMap.get?_delete (M := LLBCSharp.StateF)] at hdel
        split at hdel
        · cases hdel
        · rename_i hne
          have h1 := OwnIdEntry.congr_loanMap (GF := GF) (γt := γt) (L := L) (L' := L') (S := S) (S_sym := S_sym)
            (ρ := ρ.vars) (uMap := uMap) (bMap := bMap) (fracsEnv := fracsEnv) (loanFracsEnv := loanFracsEnv) (id := id') (v := u')
            fun ℓ hc => hL'_ne ℓ (hnot_fresh_loan ℓ fun hf => hf (.inl ⟨id', u', hdel, hc⟩))
          have h2 := OwnIdEntry.congr_env (GF := GF) (γt := γt) (L := L') (S := S) (S_sym := S_sym) (ρ₀ := ρ.vars) (ρ₁ := ρ'.vars)
            (uMap := uMap) (bMap := bMap) (fracsEnv := fracsEnv) (loanFracsEnv := loanFracsEnv) (id := id') (v := u')
            (fun _ => hρ'_id id') fun s hs => (hρ'_sym_ne s (hnot_fresh_sym s fun hf => hf (.inl ⟨id', u', hdel, hs⟩))).symm
          have h3 := OwnIdEntry.congr_symCtx (GF := GF) (γt := γt) (L := L') (S := S) (S_sym := S_sym) (S_sym' := S_sym')
            (ρ := ρ'.vars) (uMap := uMap) (bMap := bMap) (fracsEnv := fracsEnv) (loanFracsEnv := loanFracsEnv) (id := id') (v := u')
            fun s hs => (hS_sym'_ne s (hnot_fresh_sym s fun hf => hf (.inl ⟨id', u', hdel, hs⟩))).symm
          have h4 := OwnIdEntry.congr_frac (GF := GF) (γt := γt) (L := L') (S := S) (S_sym := S_sym') (ρ := ρ'.vars)
            (uMap := uMap) (bMap := bMap) (fracs := fracsEnv) (fracs' := fracsEnv') (loanFracs := loanFracsEnv)
            (loanFracs' := loanFracsEnv) (id := id') (v := u') (by simp [fracsEnv', Ne.symm hne]) rfl
          exact ((h1.trans h2).trans h3).trans h4
      iapply (BI.BigSepM.bigSepM_mono hmono); iexact Henv_rest
  ihave Hpool' : shrTokBag (GF := GF) γt L' S f_pool' ls_pool $$ [Hpool]
  · have h_clear : ∀ ls : List Loan, shrTokBag (GF := GF) γt L S f_pool ls ⊢ shrTokBag γt L' S f_pool' ls := by
      intro ls; induction ls with | nil => exact .rfl | cons ℓ' rest ih =>
        dsimp only [shrTokBag]; iintro ⟨Hhd, Htl⟩; by_cases he : ℓ' = ℓ_pp
        · subst he; isplitl []; · simp [f_pool', optShrTok]; ipureintro; trivial
          · iapply ih; iexact Htl
        · isplitl [Hhd]; · simp only [f_pool', beq_false_of_ne he, Bool.false_eq_true, ↓reduceIte]; iapply (optShrTok_congr_loanMap fun _ => (hL'_ne ℓ' he).symm); iexact Hhd
          · iapply ih; iexact Htl
    iapply h_clear; iexact Hpool
  have hperm_vr' : (valAllSymBs v_r').Perm (σ_pp :: valAllSymBs v_r) := valAllSymBs_update_borrowMut_symB hvl_r (by simpa [Val.hasNoSymB] using hnoSymB) hup_r
  have hσ_not_sb : σ_pp ∉ stateValSymBs Ω_l := fun hm => hfreshSym (mem_stateValSymBs_imp_containsSym hm)
  have hperm_symBs : (stateValSymBs Ω_r).Perm (σ_pp :: stateValSymBs Ω_l) := by
    have h_abs_sym : (Ω_r.abs.flatMap fun A => A.vals.flatMap valAllSymBs) = Ω_l.abs.flatMap (fun A => A.vals.flatMap valAllSymBs) := by
      rw [h_abs_r, List.flatMap_append]; simp [A_outer, A_pipe, valAllSymBs, hno_abs_symBs]
    have hperm_env : (stateEnvSymBs Ω_r.env).Perm (σ_pp :: stateEnvSymBs Ω_l.env) := by
      rw [h_env_set]; exact (stateEnvSymBs_insert_delete (env := Ω_l.env) (id := id_r) (w := v_r')).trans
        (List.Perm.trans (hperm_vr'.append_right _) ((List.perm_cons _).mpr (stateEnvSymBs_delete hget_r).symm))
    dsimp only [stateValSymBs]; rw [h_abs_sym]; simpa only [List.cons_append] using hperm_env.append_right _
  ihave Hsb' : symRawShrBagOf (GF := GF) γt S_sym' (stateValSymBs Ω_r) $$ [Hsb Hbag]
  · iapply (symRawShrBagOf_perm hperm_symBs).mpr; dsimp only [symRawShrBagOf]; isplitr [Hsb]
    · rw [hS_pp]; dsimp only [SymReal.shrOrig]; iexact Hbag
    · iapply (symRawShrBagOf_put_ne hσ_not_sb).mp; iexact Hsb
  ihave Houter : OwnAbsEntryNested (GF := GF) γt M L' S S_sym' ρ' ctx' (fracsAbsReq' id_outer) (fracsAbsOut' id_outer) A_outer [] [] $$ [Hauth]
  · simp only [fracsAbsReq', fracsAbsOut', beq_self_eq_true, Bool.true_or, ↓reduceIte, beq_false_of_ne hne_op, beq_false_of_ne hne_om, Bool.false_eq_true]
    iapply (joinNested_outer_entry (L' := L') (S := S) (S_sym' := S_sym') (ρ' := ρ') (ctx := ctx) (γ_sync := γ_sync) (ℓ₀ := ℓ₀) (ℓ_pp := ℓ_pp) (τ_in := τ_in)
      (id_outer := id_outer) (id_pipe := id_pipe) (id_main := id_main) (regions_outer := regions_outer) hbor hflat
      (by rw [hL'_pp, hL'_ne ℓ₀ (hnot_fresh_loan ℓ₀ fun hf => hf (.inl ⟨id_r, v_r, hget_r, hcl_of_bm (hbm_vr (ℓ := ℓ₀) hvl_r (by simp [Val.containsBorrowMut]))⟩))]) hget_outer hnoStaticReg)
    iexact Hauth
  ihave Hpipe : OwnAbsEntryNested (GF := GF) γt M L' S S_sym' ρ' ctx' (fracsAbsReq' id_pipe) (fracsAbsOut' id_pipe) A_pipe [] [] $$ []
  · simp only [fracsAbsReq', fracsAbsOut', beq_self_eq_true, Bool.true_or, Bool.or_true, ↓reduceIte, beq_false_of_ne hne_op.symm, beq_false_of_ne hne_pm, Bool.false_eq_true]
    iapply (joinNested_pipe_entry (L' := L') (S := S) (S_sym' := S_sym') (ρ' := ρ') (ctx := ctx) (γ_sync := γ_sync) (ℓ₀ := ℓ₀) (ℓ_pp := ℓ_pp) (τ_in := τ_in)
      (id_outer := id_outer) (id_pipe := id_pipe) (id_main := id_main) hne_op hnoStaticTy hget_pipe)
  ihave Hmain : OwnAbsEntryNested (GF := GF) γt M L' S S_sym' ρ' ctx' (fracsAbsReq' id_main) (fracsAbsOut' id_main) A_main [] [] $$ []
  · simp only [fracsAbsReq', fracsAbsOut', beq_self_eq_true, Bool.or_true, ↓reduceIte, hfb_u]
    iapply (joinNested_main_entry hne_om hne_pm hflat hnr hmove hnoSymB hmutPlain heq_vty htoAbs hS_pp hm_u htok_u hbm' hxs' hfb_isSome hcount_le hnoStaticTy hget_main)
  have hnoEdge_new : ∀ aid, (aid = id_outer ∨ aid = id_pipe ∨ aid = id_main) →
      edgesExtraOuts (GF := GF) edges aid = [] ∧ edgesExtraIns (GF := GF) edges aid = [] ∧
      edgesExtraShrOuts (GF := GF) edges aid = [] ∧ edgesExtraShrIns (GF := GF) edges aid = [] := by
    intro aid haid; have hna_aid : ∀ B ∈ Ω_l.abs, B.absId ≠ aid := fun B hB => by obtain ⟨h1, h2, h3⟩ := hnot_fresh_abs B hB; rcases haid with rfl | rfl | rfl <;> assumption
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [edgesExtraOuts, List.map_eq_nil_iff, List.filter_eq_nil_iff]; intro e he hbeq; obtain ⟨⟨P, hP, hPid⟩, _⟩ := hedges e he; exact hna_aid P hP (hPid.trans (beq_iff_eq.mp hbeq))
    · simp only [edgesExtraIns, List.map_eq_nil_iff, List.filter_eq_nil_iff]; intro e he hbeq; obtain ⟨_, ⟨C, hC, hCid, _⟩⟩ := hedges e he; exact hna_aid C hC (hCid.trans (beq_iff_eq.mp hbeq))
    · simp only [edgesExtraShrOuts, List.map_eq_nil_iff, List.filter_eq_nil_iff]; intro e he hbeq; obtain ⟨⟨P, hP, hPid⟩, _⟩ := hedges e he; exact hna_aid P hP (hPid.trans (beq_iff_eq.mp hbeq))
    · simp only [edgesExtraShrIns, List.map_eq_nil_iff, List.filter_eq_nil_iff]; intro e he hbeq; obtain ⟨_, ⟨C, hC, hCid, _⟩⟩ := hedges e he; exact hna_aid C hC (hCid.trans (beq_iff_eq.mp hbeq))
  ihave Habs_old : OwnAbsListNested (GF := GF) γt M L' S S_sym' ρ' ctx' fracsAbsReq' fracsAbsOut' Ω_l.abs
      (edgesExtraOuts edges) (edgesExtraIns edges) (edgesExtraShrOuts edges) (edgesExtraShrIns edges) $$ [Habs]
  · have h1 := OwnAbsListNested.congr_env (γt := γt) (M := M) (L := L) (S := S) (S_sym := S_sym) (ctx := ctx) (fracsReq := fracsAbsReq) (fracsOut := fracsAbsOut)
      (abs := Ω_l.abs) (extraOutsOf := edgesExtraOuts edges) (extraInOf := edgesExtraIns edges)
      (extraShrOutsOf := edgesExtraShrOuts edges) (extraShrInOf := edgesExtraShrIns edges) hρ'_back
    have h2 := OwnAbsListNested.congr_loanMap (γt := γt) (M := M) (L := L) (L' := L') (S := S) (S_sym := S_sym) (ρ := ρ') (ctx := ctx) (fracsReq := fracsAbsReq) (fracsOut := fracsAbsOut)
      (abs := Ω_l.abs) (extraOutsOf := edgesExtraOuts edges) (extraInOf := edgesExtraIns edges)
      (extraShrOutsOf := edgesExtraShrOuts edges) (extraShrInOf := edgesExtraShrIns edges)
      fun B hB ℓ hc => hL'_ne ℓ (hnot_fresh_loan ℓ fun hf => hf (.inr ⟨B, hB, hc⟩))
    have h3 := OwnAbsListNested.congr_symCtx (γt := γt) (M := M) (L := L') (S := S) (S_sym := S_sym) (S_sym' := S_sym') (ρ := ρ') (ctx := ctx) (fracsReq := fracsAbsReq) (fracsOut := fracsAbsOut)
      (abs := Ω_l.abs) (extraOutsOf := edgesExtraOuts edges) (extraInOf := edgesExtraIns edges)
      (extraShrOutsOf := edgesExtraShrOuts edges) (extraShrInOf := edgesExtraShrIns edges)
      fun B hB σ hc => hS_sym'_ne σ (hnot_fresh_sym σ fun hf => hf (.inr ⟨B, hB, (Bool.or_eq_true _ _).mpr (.inr hc)⟩))
    have h4 := OwnAbsListNested.congr_fracs_join (γt := γt) (M := M) (L := L') (S := S) (S_sym := S_sym') (ρ := ρ') (ctx := ctx) (q₀ := fracsAbsReq) (q₁ := fracsAbsReq') (f₀ := fracsAbsOut) (f₁ := fracsAbsOut')
      (abs := Ω_l.abs) (extraOutsOf := edgesExtraOuts edges) (extraInOf := edgesExtraIns edges)
      (extraShrOutsOf := edgesExtraShrOuts edges) (extraShrInOf := edgesExtraShrIns edges)
      (fun B hB => by obtain ⟨h1, h2, h3⟩ := hnot_fresh_abs B hB; simp [fracsAbsReq', h1, h2, h3])
      (fun B hB => by obtain ⟨h1, h2, h3⟩ := hnot_fresh_abs B hB; simp [fracsAbsOut', h1, h2, h3])
    have hno_bm_abs : ∀ C ∈ Ω_l.abs, C.containsBorrowMut ℓ₀ = Bool.false := fun C hC => Bool.eq_false_iff.mpr fun hc => by
      have hle : C.countBorrowMut ℓ₀ ≤ Ω_l.absCountBorrowMut ℓ₀ := by
        dsimp only [State.absCountBorrowMut]; generalize Ω_l.abs = Bs at hC ⊢
        induction Bs with | nil => cases hC | cons D Ds ih =>
          rw [List.map_cons, List.sum_cons]; rcases List.mem_cons.mp hC with rfl | htl
          · exact Nat.le_add_right ..
          · exact Nat.le_trans (ih htl) (Nat.le_add_left ..)
      exact (hubm ℓ₀).2.2.2 ⟨⟨id_r, v_r, hget_r, hbm_vr hvl_r (by simp [Val.containsBorrowMut])⟩, Nat.le_trans (RegionAbs.containsBorrowMut_iff_countBorrowMut_pos.mp hc) hle⟩
    have hbm_of_mem : ∀ {w : Val} {p : Loan × Ty}, p ∈ activeBorrowMutTys w → w.containsBorrowMut p.1 = Bool.true := by
      intro w; induction w with
      | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | symB _ _ | ignored _ => intro _ hp; cases hp
      | left a _ ih | right a _ ih | loanShr _ a ih => intro p hp; exact ih hp
      | borrowMut ℓ _ => intro p hp; simp only [activeBorrowMutTys, List.mem_singleton] at hp; subst hp; simp [Val.containsBorrowMut]
      | pair a b iha ihb => intro p hp; simp only [activeBorrowMutTys, List.mem_append] at hp; simp only [Val.containsBorrowMut, Bool.or_eq_true]; exact hp.imp iha ihb
    have hlm_of_mem : ∀ {w : Val} {p : Loan × Ty}, p ∈ activeLoanMutTys w → w.containsLoanMut p.1 = Bool.true := by
      intro w; induction w with
      | lit _ | rawPtr _ _ _ | bot _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | symB _ _ | ignored _ => intro _ hp; cases hp
      | left a _ ih | right a _ ih | borrowMut _ a ih | loanShr _ a ih => intro p hp; exact ih hp
      | loanMut ℓ _ => intro p hp; simp only [activeLoanMutTys, List.mem_singleton] at hp; subst hp; simp [Val.containsLoanMut]
      | pair a b iha ihb => intro p hp; simp only [activeLoanMutTys, List.mem_append] at hp; simp only [Val.containsLoanMut, Bool.or_eq_true]; exact hp.imp iha ihb
    have h5 := OwnAbsListNested.congr_ctx_on (γt := γt) (M := M) (L := L') (S := S) (S_sym := S_sym') (ρ := ρ') (c₀ := ctx) (c₁ := ctx')
      (fracsReq := fracsAbsReq') (fracsOut := fracsAbsOut') (abs := Ω_l.abs)
      (extraOutsOf := edgesExtraOuts edges) (extraInOf := edgesExtraIns edges)
      (extraShrOutsOf := edgesExtraShrOuts edges) (extraShrInOf := edgesExtraShrIns edges)
      fun B hB => by
        obtain ⟨h1, h2, h3⟩ := hnot_fresh_abs B hB
        refine ⟨by simp [ctx', joinNestedCtx, h1, h2, h3],
          fun cid _ => by simp [ctx', joinNestedCtx, h1, h2, h3],
          fun cid _ outs => by simp only [ctx', joinNestedCtx, beq_false_of_ne h1, beq_false_of_ne h2, beq_false_of_ne h3, Bool.false_or, Bool.false_eq_true, ↓reduceIte]; exact .rfl,
          fun cid _ => by simp only [ctx', joinNestedCtx, beq_false_of_ne h1, beq_false_of_ne h2, beq_false_of_ne h3, Bool.false_or, Bool.false_eq_true, ↓reduceIte]; exact .rfl,
          ?_, ?_, ?_, ?_, ?_⟩
        · intro pid hpid; obtain ⟨T, hT, hTid⟩ := hwf_wo.targets_exist B hB pid hpid; obtain ⟨t1, t2, t3⟩ := hnot_fresh_abs T hT
          simp only [ctx', joinNestedCtx, ← hTid, beq_false_of_ne t1, beq_false_of_ne t2, beq_false_of_ne t3, Bool.false_or, Bool.false_eq_true, ↓reduceIte]; exact ⟨trivial, fun _ => .rfl, .rfl⟩
        · intro p hp _ v shr; obtain ⟨w, hwB, hw⟩ := List.mem_flatMap.mp hp
          have hne : p.1 ≠ ℓ₀ := fun heq => by have hc : B.containsBorrowMut ℓ₀ = Bool.true := List.any_eq_true.mpr ⟨w, hwB, heq ▸ hbm_of_mem hw⟩; rw [hno_bm_abs B hB] at hc; cases hc
          simp only [ctx', joinNestedCtx, beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte]; exact .rfl
        · intro p hp _ v shr hv; obtain ⟨w, hwB, hw⟩ := List.mem_flatMap.mp hp
          have hne := hnot_fresh_loan p.1 fun hf => hf (State.containsLoan_of_containsLoanMut (.inr ⟨B, hB, List.any_eq_true.mpr ⟨w, hwB, hlm_of_mem hw⟩⟩))
          simp only [ctx', joinNestedCtx, beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte]; exact .rfl
        · intro ℓ τ R hp v shr; obtain ⟨C, hC, hvalC, _⟩ := hwf_pp.loan_borrow B hB ℓ τ R hp
          have hne : ℓ ≠ ℓ₀ := fun heq => by have hc : C.containsBorrowMut ℓ₀ = Bool.true := List.any_eq_true.mpr ⟨.borrowMut ℓ (.ignored τ), hvalC, by simp [Val.containsBorrowMut, heq]⟩; rw [hno_bm_abs C hC] at hc; cases hc
          simp only [ctx', joinNestedCtx, beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte]; exact .rfl
        · intro ℓ τ R hp
          have hne := hnot_fresh_loan ℓ fun hf => hf (State.containsLoan_of_containsLoanMut (hwf_pp.borrow_loan B hB ℓ τ R hp))
          simp only [ctx', joinNestedCtx, beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte]; exact ⟨trivial, fun _ _ _ => .rfl⟩
    iapply ((((h1.trans h2).trans h3).trans h4).trans h5); iexact Habs
  ihave Habs_new : OwnAbsListNested (GF := GF) γt M L' S S_sym' ρ' ctx' fracsAbsReq' fracsAbsOut'
      Ω_r.abs (edgesExtraOuts edges) (edgesExtraIns edges) (edgesExtraShrOuts edges) (edgesExtraShrIns edges) $$ [Habs_old Houter Hpipe Hmain]
  · rw [show Ω_r.abs = ((Ω_mid.abs ++ [A_outer]) ++ [A_pipe]) ++ [A_main] by simp [Ω_r, State.pushAbs], habs_mid]
    iapply OwnAbsListNested.pushAbs_join; isplitr [Hmain]
    · iapply OwnAbsListNested.pushAbs_join; isplitr [Hpipe]
      · iapply OwnAbsListNested.pushAbs_join; isplitl [Habs_old]; · iexact Habs_old
        · obtain ⟨h1, h2, h3, h4⟩ := hnoEdge_new id_outer (.inl rfl); rw [h1, h2, h3, h4]; iexact Houter
      · obtain ⟨h1, h2, h3, h4⟩ := hnoEdge_new id_pipe (.inr (.inl rfl)); rw [h1, h2, h3, h4]; iexact Hpipe
    · obtain ⟨h1, h2, h3, h4⟩ := hnoEdge_new id_main (.inr (.inr rfl)); rw [h1, h2, h3, h4]; iexact Hmain
  have hnd_r : (Ω_r.abs.map RegionAbs.absId).Nodup := by
    rw [h_abs_r, List.map_append, List.nodup_append]
    refine ⟨hnd, by dsimp only [A_outer, A_pipe, A_main]; simp [List.nodup_cons, hne_op, hne_om, hne_pm],
      fun a ha b hb heq => by
        subst heq; obtain ⟨B, hB, rfl⟩ := List.mem_map.mp ha; obtain ⟨h1, h2, h3⟩ := hnot_fresh_abs B hB
        simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, _root_.or_false] at hb
        rcases hb with h | h | h <;> simp [A_outer, A_pipe, A_main] at h <;> subst h <;> first | exact h1 rfl | exact h2 rfl | exact h3 rfl⟩
  have hup_p := val_update_borrowMut_symB_props hnotShr_vh hvl_r hmove hup_r
  have h_r_id : ∀ {w'}, Ω_r id_r = some w' → w' = v_r' := fun h => by rw [hget_r'] at h; exact (Option.some.inj h).symm
  have h_cl_shr_eq : ∀ ℓ, Ω_r.containsLoanShr ℓ ↔ Ω_l.containsLoanShr ℓ := fun ℓ => by
    constructor
    · rintro (⟨id', w', hg', hc'⟩ | ⟨B, hB, hc'⟩)
      · by_cases heq : id' = id_r
        · rw [heq] at hg'; cases h_r_id hg'; exact .inl ⟨id_r, v_r, hget_r, by rw [hup_p.1 ℓ] at hc'; exact hc'⟩
        · exact .inl ⟨id', w', (h_env_dom heq).mp hg', hc'⟩
      · rcases h_abs_mem.mp hB with hB_l | rfl | rfl | rfl
        · exact .inr ⟨B, hB_l, hc'⟩
        · simp [A_outer, RegionAbs.containsLoanShr, Val.containsLoanShr] at hc'
        · simp [A_pipe, RegionAbs.containsLoanShr] at hc'
        · have hf := hto_props.2.2.1 ℓ; dsimp only [A_main, RegionAbs.containsLoanShr] at hc'; rw [hc'] at hf; cases hf
    · rintro (⟨id', w', hg', hc'⟩ | ⟨B, hB, hc'⟩)
      · by_cases heq : id' = id_r
        · rw [heq, hget_r] at hg'; cases hg'; exact .inl ⟨id_r, v_r', hget_r', by rw [hup_p.1 ℓ]; exact hc'⟩
        · exact .inl ⟨id', w', (h_env_dom heq).mpr hg', hc'⟩
      · exact .inr ⟨B, h_abs_mem.mpr (.inl hB), hc'⟩
  have hrel : StateRelITree (E := Eff) Ω_l Ω_r k_r
      (synthesizeJoinNestedMutBorITree ℓ₀ ℓ_pp σ_pp τ_in id_outer id_pipe id_main regions_outer v₀ As f_v k_r) :=
    StateRelITree.joinNestedMutBor (k_r := k_r) (regions_outer := regions_outer)
      hlook hbor hflat hnotInBor hnotInAbs hmutPlain hfreshLoan hfreshSym
      hupd htoAbs he hfreshOuter hfreshPipe hfreshMain hne_op hne_om hne_pm _hsize hty huniq
      _hnoRef hnoSymB _haddr hnr hmove hnoStaticReg hnoStaticTy
  have hu_r : Ω_r.UniqueLoanShr := hrel.preserves_uniqueLoanShr hnd hul
  have hfz_cl : ∀ {ℓ} {z : Val} {w}, z.findSharedLoan? ℓ = some w → z.containsLoanShr ℓ = Bool.true := by
    intro ℓ z; induction z with
    | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | symB _ _ | ignored _ => intro _ h; cases h
    | left a _ ih | right a _ ih | borrowMut _ a ih => intro w h; exact ih h
    | pair a b iha ihb =>
      intro w h; simp only [Val.findSharedLoan?] at h; cases ha : a.findSharedLoan? ℓ with
      | some _ => rw [ha] at h; cases h; simp [Val.containsLoanShr, iha ha]
      | none => rw [ha] at h; simp [Val.containsLoanShr, ihb h]
    | loanShr ℓ' a ih =>
      intro w h; dsimp only [Val.findSharedLoan?] at h
      by_cases hll : ℓ' = ℓ
      · subst hll; simp [Val.containsLoanShr]
      · simp only [beq_false_of_ne hll, Bool.false_eq_true, ↓reduceIte] at h; simp [Val.containsLoanShr, ih h]
  have h_find_eq : ∀ ℓ, Ω_r.findSharedLoanVal? ℓ = Ω_l.findSharedLoanVal? ℓ := fun ℓ => by
    have fwd : ∀ w, Ω_r.findSharedLoanVal? ℓ = some w → Ω_l.findSharedLoanVal? ℓ = some w := fun w hw => by
      rcases (State.findSharedLoanVal?_eq_some_iff (hu_r ℓ)).mp hw with ⟨id', z', hg', hfz⟩ | ⟨B, hB, z', hz', hfz⟩
      · by_cases heq : id' = id_r
        · rw [heq] at hg'; cases h_r_id hg'; rw [hup_p.2.2.1 ℓ] at hfz
          exact (State.findSharedLoanVal?_eq_some_iff (hul ℓ)).mpr (.inl ⟨id_r, v_r, hget_r, hfz⟩)
        · exact (State.findSharedLoanVal?_eq_some_iff (hul ℓ)).mpr (.inl ⟨id', z', (h_env_dom heq).mp hg', hfz⟩)
      · rcases h_abs_mem.mp hB with hB_l | rfl | rfl | rfl
        · exact (State.findSharedLoanVal?_eq_some_iff (hul ℓ)).mpr (.inr ⟨B, hB_l, z', hz', hfz⟩)
        · simp [A_outer] at hz'; rcases hz' with rfl | rfl <;> simp [Val.findSharedLoan?] at hfz
        · simp [A_pipe] at hz'
        · have hf := hto_props.2.2.1 ℓ; rw [List.any_eq_true.mpr ⟨z', hz', hfz_cl hfz⟩] at hf; cases hf
    have bwd : ∀ w, Ω_l.findSharedLoanVal? ℓ = some w → Ω_r.findSharedLoanVal? ℓ = some w := fun w hw => by
      rcases (State.findSharedLoanVal?_eq_some_iff (hul ℓ)).mp hw with ⟨id', z', hg', hfz⟩ | ⟨B, hB, z', hz', hfz⟩
      · by_cases heq : id' = id_r
        · rw [heq, hget_r] at hg'; cases hg'; rw [← hup_p.2.2.1 ℓ] at hfz
          exact (State.findSharedLoanVal?_eq_some_iff (hu_r ℓ)).mpr (.inl ⟨id_r, v_r', hget_r', hfz⟩)
        · exact (State.findSharedLoanVal?_eq_some_iff (hu_r ℓ)).mpr (.inl ⟨id', z', (h_env_dom heq).mpr hg', hfz⟩)
      · exact (State.findSharedLoanVal?_eq_some_iff (hu_r ℓ)).mpr (.inr ⟨B, h_abs_mem.mpr (.inl hB), z', hz', hfz⟩)
    cases hr : Ω_r.findSharedLoanVal? ℓ with
    | some w => exact (fwd w hr).symm
    | none => cases hl : Ω_l.findSharedLoanVal? ℓ with | none => rfl | some w => exact absurd (bwd w hl) (by simp [hr])
  have h_env_abs_sum : FracMap.add (foldEnvFrac Ω_r.env fracsEnv') (foldAbsFrac Ω_r.abs fracsAbsOut') =
      FracMap.add (foldEnvFrac Ω_l.env fracsEnv) (foldAbsFrac Ω_l.abs fracsAbsOut) := by
    have h_env_sum : foldEnvFrac Ω_r.env fracsEnv' =
        FracMap.add fb_ctx (foldEnvFrac (Iris.Std.PartialMap.delete (M := LLBCSharp.StateF) Ω_l.env id_r) fracsEnv) := by
      rw [h_env_set]; exact foldEnvFrac_set_of_some fracsEnv fb_ctx hget_r
    have h_env_l : foldEnvFrac Ω_l.env fracsEnv =
        FracMap.add (FracMap.add fb_u fb_ctx) (foldEnvFrac (Iris.Std.PartialMap.delete (M := LLBCSharp.StateF) Ω_l.env id_r) fracsEnv) := by
      rw [foldEnvFrac_delete fracsEnv hget_r, hfb_split]
    have h_abs_sum : foldAbsFrac Ω_r.abs fracsAbsOut' = FracMap.add fb_u (foldAbsFrac Ω_l.abs fracsAbsOut) := by
      rw [h_abs_r, foldAbsFrac_append]
      have h_old : foldAbsFrac Ω_l.abs fracsAbsOut' = foldAbsFrac Ω_l.abs fracsAbsOut :=
        foldAbsFrac_congr fun B hB => by obtain ⟨h1, h2, h3⟩ := hnot_fresh_abs B hB; simp [fracsAbsOut', h1, h2, h3]
      have h_new : foldAbsFrac [A_outer, A_pipe, A_main] fracsAbsOut' = fb_u := by
        simp only [foldAbsFrac_cons, foldAbsFrac_nil, FracMap.add_empty]
        simp [fracsAbsOut', A_outer, A_pipe, A_main, hne_om, hne_pm, FracMap.empty_add]
      rw [h_old, h_new, FracMap.add_comm]
    rw [h_env_sum, h_abs_sum, h_env_l, FracMap.add_assoc fb_ctx, ← FracMap.add_assoc _ fb_u _, FracMap.add_comm _ fb_u,
      FracMap.add_assoc fb_u, ← FracMap.add_assoc fb_ctx fb_u _, FracMap.add_comm fb_ctx fb_u, FracMap.add_assoc (FracMap.add fb_u fb_ctx)]
  have h_cl_mut_eq : ∀ ℓ, ℓ ≠ ℓ_pp → (Ω_r.containsLoanMut ℓ ↔ Ω_l.containsLoanMut ℓ) := fun ℓ hne => by
    constructor
    · rintro (⟨id', w', hg', hc'⟩ | ⟨B, hB, hc'⟩)
      · by_cases heq : id' = id_r
        · rw [heq] at hg'; cases h_r_id hg'; exact .inl ⟨id_r, v_r, hget_r, (hup_p.2.1 ℓ) ▸ hc'⟩
        · exact .inl ⟨id', w', (h_env_dom heq).mp hg', hc'⟩
      · rcases h_abs_mem.mp hB with hB_l | rfl | rfl | rfl
        · exact .inr ⟨B, hB_l, hc'⟩
        · simp only [A_outer, RegionAbs.containsLoanMut, List.any_cons, List.any_nil, Bool.or_false, Val.containsLoanMut] at hc'
          exact False.elim (hne (beq_iff_eq.mp hc'))
        · simp [A_pipe, RegionAbs.containsLoanMut] at hc'
        · have hf := hto_props.2.2.2.1 ℓ; dsimp only [A_main, RegionAbs.containsLoanMut] at hc'; rw [hc'] at hf; cases hf
    · rintro (⟨id', w', hg', hc'⟩ | ⟨B, hB, hc'⟩)
      · by_cases heq : id' = id_r
        · rw [heq, hget_r] at hg'; cases hg'; exact .inl ⟨id_r, v_r', hget_r', (hup_p.2.1 ℓ).symm ▸ hc'⟩
        · exact .inl ⟨id', w', (h_env_dom heq).mpr hg', hc'⟩
      · exact .inr ⟨B, h_abs_mem.mpr (.inl hB), hc'⟩
  have h_cl_imp : ∀ ℓ, Ω_l.containsLoan ℓ → Ω_r.containsLoan ℓ := fun ℓ hc => by
    rcases hc with ⟨id', w', hg', hcl'⟩ | ⟨B, hB, hcl'⟩
    · by_cases heq : id' = id_r
      · rw [heq, hget_r] at hg'; cases hg'
        rcases val_containsLoan_split_borrowMut_symB hvl_r hup_r hcl' with hc_vr' | rfl | hc_v₀
        · exact .inl ⟨id_r, v_r', hget_r', hc_vr'⟩
        · exact .inr ⟨A_outer, h_abs_mem.mpr (.inr (.inl rfl)), by simp [A_outer, RegionAbs.containsLoan, RegionAbs.containsValsLoan, Val.containsLoan]⟩
        · exact .inr ⟨A_main, h_abs_mem.mpr (.inr (.inr (.inr rfl))), by
            simp only [A_main, RegionAbs.containsLoan, RegionAbs.containsValsLoan, Bool.or_eq_true]
            exact .inl (toAbs_containsLoan_of_canMove htoAbs hmove hmutPlain ℓ hc_v₀)⟩
      · exact .inl ⟨id', w', (h_env_dom heq).mpr hg', hcl'⟩
    · exact .inr ⟨B, h_abs_mem.mpr (.inl hB), hcl'⟩
  have h_cbr_eq : ∀ ℓ, Ω_l.containsBorrowShrRes ℓ → Ω_r.containsBorrowShrRes ℓ := by
    have h_val_split : ∀ {z w z' : Val} {vh : ValHole} {ℓ₀ ℓ_pp : Loan} {σ : SymId} {τ : Ty} {ℓ : Loan},
        vh.insideSharedValue = Bool.false → z.lookup vh = some (.borrowMut ℓ₀ w) →
        z.update vh (.borrowMut ℓ_pp (.symB σ τ)) = some z' → z.containsBorrowShrRes ℓ = Bool.true →
        z'.containsBorrowShrRes ℓ = Bool.true ∨ w.containsBorrowShrRes ℓ = Bool.true := by
      intro z; induction z with
      | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | symB _ _ | ignored _ =>
        intro _ _ vh _ _ _ _ _ _ hlk; rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, _, rfl⟩
        · dsimp only [Val.lookup] at hlk; cases hlk
        · rw [Val.lookup_prepend] at hlk; cases δ₀ <;> cases hlk
      | loanShr _ _ =>
        intro _ _ vh _ _ _ _ _ hns hlk; rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, _, rfl⟩
        · cases hlk
        · rw [Val.lookup_prepend] at hlk; cases δ₀ <;> first | (rw [valHole_insideSharedValue_prepend] at hns; cases hns) | cases hlk
      | left a _ ih | right a _ ih =>
        intro w z' vh _ _ _ _ _ hns hlk hup hbr; rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
        · cases hlk
        · rw [Val.lookup_prepend] at hlk; rw [Val.update_prepend] at hup; rw [valHole_insideSharedValue_prepend, Bool.or_eq_false_iff] at hns
          cases δ₀ <;> simp only [Val.lookup, Option.map_eq_some_iff] at hlk hup <;> try (cases hlk; done)
          obtain ⟨a', ha', rfl⟩ := hup; exact (ih hns.2 hlk ha' hbr).imp_left (by simp [Val.containsBorrowShrRes, ·])
      | borrowMut _ a ih =>
        intro w z' vh _ _ _ _ _ hns hlk hup hbr; rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
        · simp only [Val.lookup, Option.some.injEq] at hlk; cases hlk; exact .inr hbr
        · rw [Val.lookup_prepend] at hlk; rw [Val.update_prepend] at hup; rw [valHole_insideSharedValue_prepend, Bool.or_eq_false_iff] at hns
          cases δ₀ <;> simp only [Val.lookup, Option.map_eq_some_iff] at hlk hup <;> try (cases hlk; done)
          obtain ⟨a', ha', rfl⟩ := hup; exact (ih hns.2 hlk ha' hbr).imp_left (by simp [Val.containsBorrowShrRes, ·])
      | pair a b iha ihb =>
        intro w z' vh ℓ₀' ℓ_pp' σ τ ℓ hns hlk hup hbr; rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
        · cases hlk
        · rw [Val.lookup_prepend] at hlk; rw [Val.update_prepend] at hup; rw [valHole_insideSharedValue_prepend, Bool.or_eq_false_iff] at hns
          simp only [Val.containsBorrowShrRes, Bool.or_eq_true] at hbr; cases δ₀ <;> simp only [Val.lookup, Option.map_eq_some_iff] at hlk hup <;> try (cases hlk; done)
          · obtain ⟨a', ha', rfl⟩ := hup; exact hbr.elim (fun h => (iha hns.2 hlk ha' h).imp_left (by simp [Val.containsBorrowShrRes, ·])) (fun h => .inl (by simp [Val.containsBorrowShrRes, h]))
          · obtain ⟨b', hb', rfl⟩ := hup; exact hbr.elim (fun h => .inl (by simp [Val.containsBorrowShrRes, h])) (fun h => (ihb hns.2 hlk hb' h).imp_left (by simp [Val.containsBorrowShrRes, ·]))
    intro ℓ hc; rcases hc with ⟨id', w', hg', hbr'⟩ | ⟨B, hB, hbr'⟩
    · by_cases heq : id' = id_r
      · rw [heq, hget_r] at hg'; cases hg'; rcases h_val_split hnotShr_vh hvl_r hup_r hbr' with hc_vr' | hc_v₀
        · exact .inl ⟨id_r, v_r', hget_r', hc_vr'⟩
        · exact .inr ⟨A_main, h_abs_mem.mpr (.inr (.inr (.inr rfl))), by dsimp only [A_main, RegionAbs.containsBorrowShrRes]; rw [hto_props.2.1 ℓ]; exact hc_v₀⟩
      · exact .inl ⟨id', w', (h_env_dom heq).mpr hg', hbr'⟩
    · exact .inr ⟨B, h_abs_mem.mpr (.inl hB), hbr'⟩
  have h_lfe_eq : foldEnvFrac Ω_r.env loanFracsEnv = foldEnvFrac Ω_l.env loanFracsEnv := by
    have h_eq_f : foldEnvFrac Ω_r.env (fun id' => if id' == id_r then loanFracsEnv id_r else loanFracsEnv id') = foldEnvFrac Ω_r.env loanFracsEnv :=
      foldEnvFrac_congr fun id' _ _ => by by_cases h : id' = id_r <;> simp [h]
    rw [← h_eq_f, h_env_set, foldEnvFrac_set_of_some loanFracsEnv (loanFracsEnv id_r) hget_r]; exact (foldEnvFrac_delete loanFracsEnv hget_r).symm
  have h_total_ne : ∀ ℓ, ℓ ≠ ℓ_pp → FracMap.add f_pool' (FracMap.add (foldEnvFrac Ω_r.env fracsEnv') (foldAbsFrac Ω_r.abs fracsAbsOut')) ℓ =
      FracMap.add f_pool (FracMap.add (foldEnvFrac Ω_l.env fracsEnv) (foldAbsFrac Ω_l.abs fracsAbsOut)) ℓ := fun ℓ hne => by
    simp only [FracMap.add, f_pool', beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte]; exact congrArg (optQpAdd (f_pool ℓ)) (_root_.congrFun h_env_abs_sum ℓ)
  have h_total_isSome : ∀ ℓ, (FracMap.add f_pool' (FracMap.add (foldEnvFrac Ω_r.env fracsEnv') (foldAbsFrac Ω_r.abs fracsAbsOut')) ℓ).isSome = Bool.true →
      (FracMap.add f_pool (FracMap.add (foldEnvFrac Ω_l.env fracsEnv) (foldAbsFrac Ω_l.abs fracsAbsOut)) ℓ).isSome = Bool.true := fun ℓ hs => by
    by_cases hne : ℓ = ℓ_pp
    · rw [hne] at hs ⊢; simp only [FracMap.add, f_pool', beq_self_eq_true, ↓reduceIte, optQpAdd_none_left] at hs ⊢
      change (FracMap.add (foldEnvFrac Ω_r.env fracsEnv') (foldAbsFrac Ω_r.abs fracsAbsOut') ℓ_pp).isSome = Bool.true at hs
      rw [_root_.congrFun h_env_abs_sum ℓ_pp] at hs
      cases h_p : f_pool ℓ_pp <;> cases h_s : FracMap.add (foldEnvFrac Ω_l.env fracsEnv) (foldAbsFrac Ω_l.abs fracsAbsOut) ℓ_pp <;> simp_all [optQpAdd]
    · rwa [h_total_ne ℓ hne] at hs
  have hctx'_other : ∀ id, id ≠ id_outer → id ≠ id_pipe → id ≠ id_main →
      ctx'.consumers id = ctx.consumers id ∧
      ctx'.edgeChildTys id = ctx.edgeChildTys id ∧
      ctx'.remAbs id = ctx.remAbs id ∧
      ctx'.remAbsShr id = ctx.remAbsShr id := fun id h1 h2 h3 => by
    simp [ctx', joinNestedCtx, h1, h2, h3]
  have hctx'_new : ∀ id, (id = id_outer ∨ id = id_pipe ∨ id = id_main) →
      ctx'.childTys id = [] ∧
      (∀ cid outs, ctx'.remAbs id cid outs = iprop(emp)) ∧
      (∀ cid, ctx'.remAbsShr id cid = iprop(emp)) := fun id h => by
    rcases h with rfl | rfl | rfl <;>
      simp [NestedResCtx.childTys, ctx', joinNestedCtx, hne_op, hne_op.symm, hne_om.symm, hne_pm.symm]
  have hctx'_wf : UniversalNestedCtxWF ctx' :=
    { loanChildSlot_isChildOut := hctx.loanChildSlot_isChildOut
      hresLoan_dup := fun ℓ v shr hv => by
        dsimp only [ctx', joinNestedCtx]
        split
        · iintro #H; isplitl [] <;> iexact H
        · exact hctx.hresLoan_dup ℓ v shr hv
      hresLoan_indep := fun ℓ v shr hv₁ hv₂ => by
        dsimp only [ctx', joinNestedCtx]
        split
        · exact .rfl
        · exact hctx.hresLoan_indep ℓ v shr hv₁ hv₂
      hresBor_dup := fun ℓ v shr => by
        dsimp only [ctx', joinNestedCtx]
        split
        · iintro #H; isplitl [] <;> iexact H
        · exact hctx.hresBor_dup ℓ v shr }
  imodintro; iexists L', S_sym', ctx', ρ', fracsEnv', fracsAbsReq', fracsAbsOut', f_pool'
  isplitl []; · ipureintro; exact ⟨hwf_wo', hwf_pp', hctx'_wf, hctx'_other, hctx'_new, hρ'_back, fun σ hnf => ⟨hρ'_sym_ne σ (hnot_fresh_sym σ hnf), hS_sym'_ne σ (hnot_fresh_sym σ hnf)⟩, hρ'_id, fun ℓ hnf => hL'_ne ℓ (hnot_fresh_loan ℓ hnf)⟩
  isplitr [Hwp]
  · iexists edges; isplitl []
    · ipureintro; refine ⟨⟨hnd_r, hperm_symBs.nodup_iff.mpr (List.nodup_cons.mpr ⟨hσ_not_sb, hsb_nd⟩), ?_, ?_, hls, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hS_ext, ?_⟩, ?_⟩
      · intro σ hm; rcases List.mem_cons.mp (hperm_symBs.subset hm) with rfl | htl
        · simp [hS_pp]
        · rw [hS_sym'_ne σ (fun heq => hσ_not_sb (heq ▸ htl))]; exact hsb_some σ htl
      · intro B hB p hp hnp; rcases h_abs_mem.mp hB with hB_l | rfl | rfl | rfl
        · have hne_σ := hnot_fresh_sym p.symId fun hf => hf (.inr ⟨B, hB_l, (Bool.or_eq_true _ _).mpr (.inr (List.any_eq_true.mpr ⟨p, hp, by
            cases p with | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ => cases hnp | projLoans _ _ _ | projBorrows _ _ _ => simp [AbsProj.containsSym, AbsProj.symId]⟩))⟩)
          rw [hS_sym'_ne p.symId hne_σ]; exact hproj_some B hB_l p hp hnp
        · cases hp
        · rcases List.mem_append.mp hp with hp | hp <;> obtain ⟨_, _, rfl⟩ := List.mem_map.mp hp <;> simp [AbsProj.isPending, AbsProj.isPendingProjLoans, AbsProj.isPendingProjBorrows] at hnp
        · simp only [A_main, List.mem_append, List.mem_map] at hp; rcases hp with hp_as | ⟨_, _, rfl⟩
          · rw [hto_props.1] at hp_as; cases hp_as
          · exact ⟨_, hS_pp, fun hno => ShrSpineOK_of_SymTyMatchesOwn hm_u hno⟩
      · intro ℓ hs; have hne : ℓ ≠ ℓ_pp := by rintro rfl; simp [f_pool'] at hs
        simp only [f_pool', beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte] at hs; exact hcov ℓ hs
      · intro ℓ hc; have hc_l := (h_cl_shr_eq ℓ).mp hc; have hne := hnot_fresh_loan ℓ fun hf => hf (State.containsLoan_of_containsLoanShr hc_l)
        simp only [f_pool', beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte]; exact hpool_res ℓ hc_l
      · intro ℓ ⟨id', w', hg', hc'⟩
        have hne := hnot_fresh_loan ℓ fun hf => hf (State.containsLoan_of_containsLoanShr ((h_cl_shr_eq ℓ).mp (.inl ⟨id', w', hg', hc'⟩)))
        rw [h_total_ne ℓ hne, h_lfe_eq]; by_cases heq : id' = id_r
        · rw [heq] at hg'; cases h_r_id hg'; exact hshr_e ℓ ⟨id_r, v_r, hget_r, by rw [hup_p.1 ℓ] at hc'; exact hc'⟩
        · exact hshr_e ℓ ⟨id', w', (h_env_dom heq).mp hg', hc'⟩
      · intro ℓ B hB hc; rcases h_abs_mem.mp hB with hB_l | rfl | rfl | rfl
        · have hne := hnot_fresh_loan ℓ fun hf => hf (State.containsLoan_of_containsLoanShr (.inr ⟨B, hB_l, hc⟩))
          obtain ⟨h1, h2, h3⟩ := hnot_fresh_abs B hB_l; rw [h_total_ne ℓ hne]; simpa [fracsAbsReq', h1, h2, h3] using hshr_a ℓ B hB_l hc
        · simp [A_outer, RegionAbs.containsLoanShr, Val.containsLoanShr] at hc
        · simp [A_pipe, RegionAbs.containsLoanShr] at hc
        · have hf := hto_props.2.2.1 ℓ; dsimp only [A_main, RegionAbs.containsLoanShr] at hc; rw [hc] at hf; cases hf
      · intro ℓ q hq; obtain ⟨hbr_l, hns_l, hft_l⟩ := hqt ℓ q hq; have hne := hnot_fresh_loan ℓ fun hf => not_containsBorrowShrRes_of_freshLoan_local hf hbr_l
        refine ⟨h_cbr_eq ℓ hbr_l, fun hns_r => hns_l ((h_cl_shr_eq ℓ).mp hns_r), ?_⟩; rw [h_total_ne ℓ hne]; exact hft_l
      · intro ℓ hs; exact hS ℓ (h_total_isSome ℓ hs)
      · intro ℓ v_shr hfind; rw [h_find_eq ℓ] at hfind; obtain ⟨u_pl, hv_s, hSℓ, hno_pl, hvm⟩ := hval ℓ v_shr hfind
        refine ⟨u_pl, hv_s, hSℓ, hno_pl, ((hvm.congr_loanMap fun ℓ₀ hc => ?_).congr_env fun σ₀ hc => ?_).congr_symCtx fun σ₀ hc => ?_⟩
        · exact (hL'_ne ℓ₀ (hnot_fresh_loan ℓ₀ fun hf => hf (containsLoan_of_findSharedLoanVal? hfind (.inr hc)))).symm
        · exact (hρ'_sym_ne σ₀ (hnot_fresh_sym σ₀ (not_freshSym_of_findSharedLoanVal? hfind hc))).symm
        · exact (hS_sym'_ne σ₀ (hnot_fresh_sym σ₀ (not_freshSym_of_findSharedLoanVal? hfind (valContainsSym_of_valContainsSymB hc)))).symm
      · exact (hagree.congr_env (fun σ hnf => (hρ'_sym_ne σ (hnot_fresh_sym σ hnf)).symm)).congr_state (fun ℓ _ _ => h_find_eq ℓ) (fun ℓ _ => h_find_eq ℓ)
      · intro ℓ ℓ_pl hLℓ; obtain ⟨hcl, hnls, hnlm, hLl⟩ := hL_ext ℓ ℓ_pl hLℓ; have hne := hnot_fresh_loan ℓ fun hf => hf hcl
        exact ⟨h_cl_imp ℓ hcl, fun h => hnls ((h_cl_shr_eq ℓ).mp h), fun h => hnlm ((h_cl_mut_eq ℓ hne).mp h), (hL'_ne ℓ hne).trans hLl⟩
      · intro P hP
        rcases h_abs_mem.mp hP with hP_l | rfl | rfl | rfl
        · obtain ⟨h1, h2, h3⟩ := hnot_fresh_abs P hP_l
          have hcons_P : ctx'.consumers P.absId = ctx.consumers P.absId := (hctx'_other P.absId h1 h2 h3).1
          refine ⟨hcons_P ▸ (hperEdge P hP_l).1, fun cid => ?_,
            fun cid => by rw [(hctx'_other P.absId h1 h2 h3).2.1]; exact (hperEdge P hP_l).2.2.1 cid,
            by rw [hcons_P, (hperEdge P hP_l).2.2.2]⟩
          rw [hcons_P, (hperEdge P hP_l).2.1 cid]
          constructor
          · rintro ⟨C, hC, rfl, hCw⟩; exact ⟨C, h_abs_mem.mpr (.inl hC), rfl, hCw⟩
          · rintro ⟨C, hC, rfl, hCw⟩
            rcases h_abs_mem.mp hC with hC_l | rfl | rfl | rfl
            · exact ⟨C, hC_l, rfl, hCw⟩
            · cases hCw
            · simp only [A_pipe, List.mem_singleton] at hCw; exact absurd hCw h1
            · simp only [A_main, List.mem_singleton] at hCw; exact absurd hCw h2
        · have hcons_o : ctx'.consumers A_outer.absId = [id_pipe] := by
            simp [A_outer, ctx', joinNestedCtx]
          have hA_cons_o : A_outer.consumers = [id_pipe] := rfl
          refine ⟨by rw [hcons_o]; simp, fun cid => ?_, fun cid => ?_,
            by rw [hcons_o, hA_cons_o]⟩
          · rw [hcons_o, List.mem_singleton]
            constructor
            · rintro rfl; exact ⟨A_pipe, h_abs_mem.mpr (.inr (.inr (.inl rfl))), rfl, by simp [A_pipe, A_outer]⟩
            · rintro ⟨C, hC, rfl, hCw⟩
              rcases h_abs_mem.mp hC with hC_l | rfl | rfl | rfl
              · obtain ⟨T, hT, hTid⟩ := hwf_wo.targets_exist C hC_l A_outer.absId hCw
                exact False.elim ((hnot_fresh_abs T hT).1 hTid)
              · cases hCw
              · rfl
              · simp only [A_main, A_outer, List.mem_singleton] at hCw; exact False.elim (hne_op hCw)
          · simp only [A_outer, ctx', joinNestedCtx, beq_self_eq_true, Bool.true_or, ↓reduceIte,
              RegionAbs.edgeOutTysFor, List.find?]
            split <;> rfl
        · have hcons_p : ctx'.consumers A_pipe.absId = [id_main] := by
            simp [A_pipe, ctx', joinNestedCtx, hne_op.symm]
          have hA_cons_p : A_pipe.consumers = [id_main] := rfl
          refine ⟨by rw [hcons_p]; simp, fun cid => ?_, fun cid => ?_,
            by rw [hcons_p, hA_cons_p]⟩
          · rw [hcons_p, List.mem_singleton]
            constructor
            · rintro rfl; exact ⟨A_main, h_abs_mem.mpr (.inr (.inr (.inr rfl))), rfl, by simp [A_main, A_pipe]⟩
            · rintro ⟨C, hC, rfl, hCw⟩
              rcases h_abs_mem.mp hC with hC_l | rfl | rfl | rfl
              · obtain ⟨T, hT, hTid⟩ := hwf_wo.targets_exist C hC_l A_pipe.absId hCw
                exact False.elim ((hnot_fresh_abs T hT).2.1 hTid)
              · cases hCw
              · simp only [A_pipe, List.mem_singleton] at hCw; exact False.elim (hne_op hCw.symm)
              · rfl
          · simp only [A_pipe, ctx', joinNestedCtx, beq_false_of_ne hne_op.symm, beq_self_eq_true,
              Bool.false_or, Bool.true_or, ↓reduceIte, RegionAbs.edgeOutTysFor, List.find?]
            split <;> rfl
        · have hcons_m : ctx'.consumers A_main.absId = [] := by
            simp [A_main, ctx', joinNestedCtx, hne_om.symm, hne_pm.symm]
          have hA_cons_m : A_main.consumers = [] := rfl
          refine ⟨by rw [hcons_m]; exact List.nodup_nil, fun cid => ?_, fun cid => ?_,
            by rw [hcons_m, hA_cons_m]⟩
          · rw [hcons_m, List.mem_nil_iff, false_iff]
            rintro ⟨C, hC, rfl, hCw⟩
            rcases h_abs_mem.mp hC with hC_l | rfl | rfl | rfl
            · obtain ⟨T, hT, hTid⟩ := hwf_wo.targets_exist C hC_l A_main.absId hCw
              exact (hnot_fresh_abs T hT).2.2 hTid
            · cases hCw
            · simp only [A_pipe, A_main, List.mem_singleton] at hCw; exact hne_om hCw.symm
            · simp only [A_main, List.mem_singleton] at hCw; exact hne_pm hCw.symm
          · simp [A_main, ctx', joinNestedCtx, hne_om.symm, hne_pm.symm, RegionAbs.edgeOutTysFor]
      · intro e he; obtain ⟨⟨P, hP, hPid⟩, ⟨C, hC, hCid, hPw⟩⟩ := hedges e he
        exact ⟨⟨P, h_abs_mem.mpr (.inl hP), hPid⟩, ⟨C, h_abs_mem.mpr (.inl hC), hCid, hPw⟩⟩
    · iframe Henv_new Habs_new Hpool' Hsb'
  · iexact Hwp

end JoinMutBorHelpers

end LeanDev.LLBCSharp.IrisWP
