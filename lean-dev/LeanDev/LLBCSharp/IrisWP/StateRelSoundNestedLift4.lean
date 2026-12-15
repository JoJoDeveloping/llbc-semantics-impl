import LeanDev.LLBCSharp.IrisWP.StateRelSoundNestedLift3
import LeanDev.LLBCSharp.IrisWP.ReborrowNestedLift

/-!
# Stage 1b Nested Lifting of `substLoan` and `mergeAbs` (`StateRelSoundNestedLift4`)

Lifts two more Stage 1a non-reborrow `StateRelITree` constructors directly onto
`NestedReorgBaseWF` and `OwnStateNestedBaseFrameAt` (without `StateNoNestedRef`,
`noPendingProjs`, or `noWaitsOn`):

1. `stateRel_substLoan_nested_sound` (under `hloanChild`, re-keying `ctx` via `ctx.swapLoan ℓ_new ℓ_old`)
2. `stateRel_mergeAbs_nested_sound` (under `hnoWaiter`, `hnoCancelLoan`, and the Stage 1a
   disjointness/freshness conditions; returns `ctx' := rbFreshCtx ctx A.absId`)
-/

namespace LeanDev.LLBCSharp.IrisWP

open _root_.Iris _root_.Iris.Std _root_.Iris.Algebra _root_.Iris.BI
open _root_.Iris.ProofMode
open LeanDev.LLBC.Iris
open LeanDev.LLBCSharp

/-! ## Section 1: `substLoan` Soundness (Lifted) -/

section NestedSubstLoan

variable {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
  {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private def swapLoan_lift (ℓ_new ℓ_old ℓ : Loan) : Loan :=
  if ℓ == ℓ_old then ℓ_new else if ℓ == ℓ_new then ℓ_old else ℓ

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem swapLoan_involutive_lift (ℓ_new ℓ_old ℓ : Loan) :
    swapLoan_lift ℓ_new ℓ_old (swapLoan_lift ℓ_new ℓ_old ℓ) = ℓ := by
  dsimp only [swapLoan_lift]
  by_cases h1 : ℓ = ℓ_old
  · rw [h1]; by_cases h2 : ℓ_new = ℓ_old <;> simp [h2]
  · by_cases h2 : ℓ = ℓ_new
    · rw [h2]; simp
    · simp [h1, h2]

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem swapLoan_inj_lift (ℓ_new ℓ_old : Loan) :
    Function.Injective (swapLoan_lift ℓ_new ℓ_old) :=
  fun _ _ h => by simpa [swapLoan_involutive_lift] using congrArg (swapLoan_lift ℓ_new ℓ_old) h

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem swapLoan_eq_iff_lift (ℓ_new ℓ_old a b : Loan) :
    swapLoan_lift ℓ_new ℓ_old a = b ↔ a = swapLoan_lift ℓ_new ℓ_old b :=
  ⟨fun h => by subst h; exact (swapLoan_involutive_lift ℓ_new ℓ_old _).symm,
   fun h => by rw [h, swapLoan_involutive_lift]⟩

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem swapLoan_subst_self_lift {ℓ_new ℓ_old ℓ : Loan} (hne : ℓ ≠ ℓ_new) :
    (if ℓ == ℓ_old then ℓ_new else ℓ) = swapLoan_lift ℓ_new ℓ_old ℓ := by
  simp [swapLoan_lift, hne]

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem not_containsBorrowShrRes_of_freshLoan_s4 {Ω : State} {ℓ : Loan}
    (hfresh : Ω.FreshLoan ℓ) : ¬ Ω.containsBorrowShrRes ℓ := by
  rintro (⟨id, v, hg, hc⟩ | ⟨A, hA, hc⟩)
  · exact hfresh (.inl ⟨id, v, hg, valContainsLoan_of_containsBorrowShrRes ((valContainsBorrowShrRes_eq ℓ v).trans hc)⟩)
  · exact hfresh (.inr ⟨A, hA, regionAbs_containsLoan_of_containsBorrowShrRes hc⟩)

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem val_containsSym_substLoan_lift (ℓ_new ℓ_old : Loan) (v : Val) (σ : SymId) :
    (v.substLoan ℓ_new ℓ_old).containsSym σ = v.containsSym σ := by
  induction v <;> simp [Val.substLoan, Val.containsSym, *]

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem val_containsLoan_false_of_fresh_lift {Ω : State} {ℓ : Loan}
    (hf : Ω.FreshLoan ℓ) {id : Ident} {v : Val} (hg : Ω id = some v) : v.containsLoan ℓ = Bool.false :=
  Bool.eq_false_iff.mpr fun hc => hf (.inl ⟨id, v, hg, hc⟩)

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem absVal_containsLoan_false_of_fresh_lift {Ω : State} {ℓ : Loan}
    (hf : Ω.FreshLoan ℓ) {A : RegionAbs} (hA : A ∈ Ω.abs) {v : Val} (hv : v ∈ A.vals) :
    v.containsLoan ℓ = Bool.false :=
  Bool.eq_false_iff.mpr fun hc =>
    hf (.inr ⟨A, hA, by simp [RegionAbs.containsLoan, RegionAbs.containsValsLoan]; exact .inl ⟨v, hv, hc⟩⟩)

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem val_substLoan_props_lift (ℓ_new ℓ_old : Loan) {v : Val}
    (hno : v.containsLoan ℓ_new = Bool.false) :
    activeLoanMutTys (v.substLoan ℓ_new ℓ_old) =
      (activeLoanMutTys v).map (fun p => (swapLoan_lift ℓ_new ℓ_old p.1, p.2)) ∧
    activeBorrowMutTys (v.substLoan ℓ_new ℓ_old) =
      (activeBorrowMutTys v).map (fun p => (swapLoan_lift ℓ_new ℓ_old p.1, p.2)) ∧
    (∀ ℓ, (v.substLoan ℓ_new ℓ_old).containsBorrowShrRes ℓ = v.containsBorrowShrRes (swapLoan_lift ℓ_new ℓ_old ℓ)) ∧
    (∀ ℓ, (v.substLoan ℓ_new ℓ_old).containsLoanShr ℓ = v.containsLoanShr (swapLoan_lift ℓ_new ℓ_old ℓ)) ∧
    (∀ ℓ, (v.substLoan ℓ_new ℓ_old).findSharedLoan? ℓ =
      (v.findSharedLoan? (swapLoan_lift ℓ_new ℓ_old ℓ)).map (Val.substLoan ℓ_new ℓ_old)) ∧
    valHasNoBorrowMutAndLoans (v.substLoan ℓ_new ℓ_old) = valHasNoBorrowMutAndLoans v ∧
    (v.substLoan ℓ_new ℓ_old).isBot = v.isBot := by
  induction v with
  | lit _ | rawPtr _ _ _ | bot _ | sym _ _ | symB _ _ | ignored _ =>
    simp [Val.substLoan, activeLoanMutTys, activeBorrowMutTys, Val.containsBorrowShrRes,
      Val.containsLoanShr, Val.findSharedLoan?, valHasNoBorrowMutAndLoans, Val.isBot]
  | loanMut ℓ τ =>
    have hne : ℓ ≠ ℓ_new := fun he => by subst he; simp [Val.containsLoan] at hno
    simp only [Val.substLoan, swapLoan_subst_self_lift hne]
    exact ⟨rfl, rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, rfl, rfl⟩
  | borrowMut ℓ v ih =>
    simp only [Val.containsLoan, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hno
    obtain ⟨iha, _, ihbr, ihls, ihfl, _, _⟩ := ih hno.2
    refine ⟨by simp [Val.substLoan, activeLoanMutTys, iha],
      by dsimp only [Val.substLoan, activeBorrowMutTys]; rw [Val.ty_substLoan, swapLoan_subst_self_lift hno.1.symm]; rfl,
      ihbr, ihls, ihfl, rfl, rfl⟩
  | loanShr ℓ v ih =>
    simp only [Val.containsLoan, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hno
    obtain ⟨iha, ihb, ihbr, ihls, ihfl, _, _⟩ := ih hno.2
    refine ⟨iha, ihb, ihbr, fun ℓ' => ?_, fun ℓ' => ?_, rfl, rfl⟩
    · simp only [Val.substLoan, Val.containsLoanShr, ihls ℓ', swapLoan_subst_self_lift hno.1.symm]
      congr 1; exact Bool.eq_iff_iff.mpr (by simp only [beq_iff_eq]; exact (swapLoan_eq_iff_lift ℓ_new ℓ_old _ _).symm)
    · simp only [Val.substLoan, Val.findSharedLoan?, swapLoan_subst_self_lift hno.1.symm]
      have heq : ((swapLoan_lift ℓ_new ℓ_old ℓ == ℓ') = (ℓ == swapLoan_lift ℓ_new ℓ_old ℓ')) :=
        Bool.eq_iff_iff.mpr (by simp only [beq_iff_eq]; exact swapLoan_eq_iff_lift ℓ_new ℓ_old _ _)
      rw [heq]; cases ℓ == swapLoan_lift ℓ_new ℓ_old ℓ' <;> simp [ihfl ℓ']
  | borrowShr ℓ τ | borrowRes ℓ τ =>
    have hne : ℓ ≠ ℓ_new := fun he => by subst he; simp [Val.containsLoan] at hno
    refine ⟨rfl, rfl, fun ℓ' => ?_, fun _ => rfl, fun _ => rfl, rfl, rfl⟩
    all_goals
      simp only [Val.substLoan, Val.containsBorrowShrRes, swapLoan_subst_self_lift hne]
      exact Bool.eq_iff_iff.mpr (by simp only [beq_iff_eq]; exact (swapLoan_eq_iff_lift ℓ_new ℓ_old _ _).symm)
  | left v _ ih | right v _ ih =>
    obtain ⟨iha, ihb, ihbr, ihls, ihfl, ihn, _⟩ := ih hno
    exact ⟨iha, ihb, ihbr, ihls, ihfl, ihn, rfl⟩
  | pair v₀ v₁ ih₀ ih₁ =>
    simp only [Val.containsLoan, Bool.or_eq_false_iff] at hno
    obtain ⟨a₀, b₀, br₀, ls₀, fl₀, n₀, _⟩ := ih₀ hno.1
    obtain ⟨a₁, b₁, br₁, ls₁, fl₁, n₁, _⟩ := ih₁ hno.2
    exact ⟨by simp [Val.substLoan, activeLoanMutTys, a₀, a₁],
      by simp [Val.substLoan, activeBorrowMutTys, b₀, b₁],
      fun ℓ => by simp [Val.substLoan, Val.containsBorrowShrRes, br₀, br₁],
      fun ℓ => by simp [Val.substLoan, Val.containsLoanShr, ls₀, ls₁],
      fun ℓ => by simp only [Val.substLoan, Val.findSharedLoan?, fl₀ ℓ, fl₁ ℓ]; cases v₀.findSharedLoan? _ <;> simp,
      by simp [Val.substLoan, valHasNoBorrowMutAndLoans, n₀, n₁], rfl⟩

private theorem val_containsTopBorrowShrRes_substLoan_lift (ℓ_new ℓ_old : Loan) {v : Val}
    (hno : v.containsLoan ℓ_new = Bool.false) :
    ∀ ℓ, (v.substLoan ℓ_new ℓ_old).containsTopBorrowShrRes ℓ =
      v.containsTopBorrowShrRes (swapLoan_lift ℓ_new ℓ_old ℓ) := by
  induction v with
  | lit _ | rawPtr _ _ _ | bot _ | sym _ _ | symB _ _ | ignored _ | loanMut _ _ | loanShr _ _ =>
    exact fun _ => rfl
  | borrowMut _ v ih =>
    simp only [Val.containsLoan, Bool.or_eq_false_iff] at hno
    exact ih hno.2
  | borrowShr ℓ τ | borrowRes ℓ τ =>
    have hne : ℓ ≠ ℓ_new := fun he => by subst he; simp [Val.containsLoan] at hno
    intro ℓ'
    simp only [Val.substLoan, Val.containsTopBorrowShrRes, swapLoan_subst_self_lift hne]
    exact Bool.eq_iff_iff.mpr (by simp only [beq_iff_eq]; exact swapLoan_eq_iff_lift ℓ_new ℓ_old _ _)
  | left v _ ih | right v _ ih => exact ih hno
  | pair v₀ v₁ ih₀ ih₁ =>
    simp only [Val.containsLoan, Bool.or_eq_false_iff] at hno
    intro ℓ
    simp [Val.substLoan, Val.containsTopBorrowShrRes, ih₀ hno.1 ℓ, ih₁ hno.2 ℓ]

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem shrTokBag_map_lift {γt : LLBC.ThreadId} (σ : Loan → Loan)
    (L : Loan → LLBC.Loan) (S : ShrCtx) (f : FracMap) (ls : List Loan) :
    shrTokBag (GF := GF) γt (fun ℓ => L (σ ℓ)) (fun ℓ => S (σ ℓ)) (fun ℓ => f (σ ℓ)) ls =
      shrTokBag γt L S f (ls.map σ) := by
  induction ls with
  | nil => rfl
  | cons ℓ ls ih => dsimp only [shrTokBag, List.map_cons]; rw [ih]; rfl

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem swapLoan_single_lift (ℓ_new ℓ_old ℓ : Loan) (q : ShrFrac) :
    (fun ℓ' => FracMap.single ℓ q (swapLoan_lift ℓ_new ℓ_old ℓ')) =
      FracMap.single (swapLoan_lift ℓ_new ℓ_old ℓ) q := by
  funext ℓ'; dsimp only [FracMap.single]
  by_cases h : swapLoan_lift ℓ_new ℓ_old ℓ' = ℓ
  · have h' : ℓ' = swapLoan_lift ℓ_new ℓ_old ℓ := (swapLoan_eq_iff_lift ℓ_new ℓ_old _ _).mp h
    simp [h', swapLoan_involutive_lift]
  · have h' : ℓ' ≠ swapLoan_lift ℓ_new ℓ_old ℓ := fun he => h ((swapLoan_eq_iff_lift ℓ_new ℓ_old _ _).mpr he)
    simp [h, h']

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem ownShrPayload_substLoan_lift {γt : LLBC.ThreadId} {L : Loan → LLBC.Loan} {S : ShrCtx}
    {ρ : DataEnv} {q : PosFrac} {a : PL.Addr} {fb fl : FracMap}
    {S_sym : SymCtx} {ℓ_new ℓ_old : Loan} {v : Val} {v_llbc : LLBC.Val} {hv : DataVal}
    (hno : v.containsLoan ℓ_new = Bool.false) :
    OwnShrPayload (GF := GF) γt L S ρ q a fb fl v v_llbc hv S_sym ⊢
      OwnShrPayload γt (fun ℓ => L (swapLoan_lift ℓ_new ℓ_old ℓ))
        (fun ℓ => S (swapLoan_lift ℓ_new ℓ_old ℓ)) ρ q a
        (fun ℓ => fb (swapLoan_lift ℓ_new ℓ_old ℓ)) (fun ℓ => fl (swapLoan_lift ℓ_new ℓ_old ℓ))
        (v.substLoan ℓ_new ℓ_old) v_llbc hv S_sym := by
  induction v generalizing q a fb fl v_llbc hv with
  | lit _ | rawPtr _ _ _ =>
    dsimp only [Val.substLoan, OwnShrPayload]; iintro ⟨%⟨h1, h2, h3, h4⟩, Hc⟩
    iframe Hc; ipureintro; exact ⟨h1, h2, by rw [h3]; rfl, by rw [h4]; rfl⟩
  | ignored _ =>
    dsimp only [Val.substLoan, OwnShrPayload]; iintro ⟨%⟨h1, h2, h3, h4, h5, h6⟩, Hc⟩
    iframe Hc; ipureintro; exact ⟨h1, h2, h3, h4, by rw [h5]; rfl, by rw [h6]; rfl⟩
  | sym _ _ =>
    dsimp only [Val.substLoan, OwnShrPayload]; iintro ⟨%⟨h1, h2, h3, h4, h5⟩, Hc⟩
    iframe Hc; ipureintro; exact ⟨h1, h2, h3, by rw [h4]; rfl, by rw [h5]; rfl⟩
  | symB _ _ =>
    dsimp only [Val.substLoan, OwnShrPayload]
    iintro ⟨%shrOrig, %⟨h1, h2, h3, h4, h5, h6, h7⟩, Hc⟩
    iexists shrOrig; iframe Hc; ipureintro
    exact ⟨h1, h2, h3, h4, h5, by rw [h6]; rfl, by rw [h7]; rfl⟩
  | bot _ =>
    dsimp only [Val.substLoan, OwnShrPayload]; iintro ⟨%τ', %⟨h1, h2, h3, h4⟩, Hc⟩
    iexists τ'; iframe Hc; ipureintro; exact ⟨h1, h2, by rw [h3]; rfl, by rw [h4]; rfl⟩
  | loanMut ℓ τ =>
    have hne : ℓ ≠ ℓ_new := fun he => by subst he; simp [Val.containsLoan] at hno
    dsimp only [Val.substLoan, OwnShrPayload]; rw [swapLoan_subst_self_lift hne]
    iintro ⟨%τ', %⟨h1, h2, h3, h4⟩, Haddr⟩; iexists τ'; rw [swapLoan_involutive_lift]
    iframe Haddr; ipureintro; exact ⟨h1, h2, by rw [h3]; rfl, by rw [h4]; rfl⟩
  | pair v₀ v₁ ih₀ ih₁ =>
    simp only [Val.containsLoan, Bool.or_eq_false_iff] at hno
    dsimp only [Val.substLoan, OwnShrPayload]
    iintro ⟨%vl₀, %vl₁, %hv₀, %hv₁, %fb₀, %fb₁, %fl₀, %fl₁, %⟨h1, h2, h3, h4⟩, H₀, H₁⟩
    iexists vl₀, vl₁, hv₀, hv₁,
      (fun ℓ => fb₀ (swapLoan_lift ℓ_new ℓ_old ℓ)), (fun ℓ => fb₁ (swapLoan_lift ℓ_new ℓ_old ℓ)),
      (fun ℓ => fl₀ (swapLoan_lift ℓ_new ℓ_old ℓ)), (fun ℓ => fl₁ (swapLoan_lift ℓ_new ℓ_old ℓ))
    isplitl []; · ipureintro; exact ⟨h1, h2, by rw [h3]; rfl, by rw [h4]; rfl⟩
    · isplitl [H₀]; · iapply (ih₀ hno.1); iexact H₀
      · iapply (ih₁ hno.2); iexact H₁
  | left v _ ih | right v _ ih =>
    dsimp only [Val.substLoan, OwnShrPayload]; iintro ⟨%vl, %τ', %hv', %h1, Htag, Hv, Hpad⟩
    iexists vl, τ', hv'; isplitl []; · ipureintro; exact h1
    iframe Htag Hpad; iapply (ih hno); iexact Hv
  | borrowMut ℓ v ih =>
    simp only [Val.containsLoan, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hno
    dsimp only [Val.substLoan, OwnShrPayload]; rw [swapLoan_subst_self_lift hno.1.symm]
    iintro ⟨%a', %vi, %h1, Haddr, Hc, Hv⟩; iexists a', vi; rw [swapLoan_involutive_lift]
    isplitl []; · ipureintro; exact h1
    iframe Haddr Hc; iapply (ih hno.2); iexact Hv
  | loanShr ℓ v ih =>
    simp only [Val.containsLoan, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hno
    dsimp only [Val.substLoan, OwnShrPayload]; rw [swapLoan_subst_self_lift hno.1.symm]
    iintro ⟨%qk, %qo, %vi, %fli, %⟨h1, h2, h3, h4⟩, Haddr, Hv⟩
    iexists qk, qo, vi, (fun ℓ' => fli (swapLoan_lift ℓ_new ℓ_old ℓ')); rw [swapLoan_involutive_lift]
    isplitl []
    · ipureintro; refine ⟨h1, h2, h3, ?_⟩
      rw [h4, ← swapLoan_single_lift ℓ_new ℓ_old ℓ qo.toShrFrac]; rfl
    · iframe Haddr; iapply (ih hno.2); iexact Hv
  | borrowShr ℓ τ | borrowRes ℓ τ =>
    have hne : ℓ ≠ ℓ_new := fun he => by subst he; simp [Val.containsLoan] at hno
    dsimp only [Val.substLoan, OwnShrPayload]; rw [swapLoan_subst_self_lift hne]
    iintro ⟨%q', %a_pl, %u_pl, %hv_s, %⟨h1, h2, h3, h4, h5⟩, Hshr, Haddr, Hc⟩
    iexists q', a_pl, u_pl, hv_s; rw [swapLoan_involutive_lift]
    isplitl []
    · ipureintro; exact ⟨h1, h2, h3, by rw [h4, swapLoan_single_lift], by rw [h5]; rfl⟩
    · iframe Hshr Haddr Hc

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem ownValLoanFrac_substLoan_lift {γt : LLBC.ThreadId} {L : Loan → LLBC.Loan} {S : ShrCtx}
    {ρ : DataEnv} {fb fl : FracMap}
    {S_sym : SymCtx} {ℓ_new ℓ_old : Loan} {v : Val} {v_llbc : LLBC.Val} {hv : DataVal}
    (hno : v.containsLoan ℓ_new = Bool.false) :
    OwnValLoanFrac (GF := GF) γt L S ρ fb fl v v_llbc hv S_sym ⊢
      OwnValLoanFrac γt (fun ℓ => L (swapLoan_lift ℓ_new ℓ_old ℓ))
        (fun ℓ => S (swapLoan_lift ℓ_new ℓ_old ℓ)) ρ
        (fun ℓ => fb (swapLoan_lift ℓ_new ℓ_old ℓ)) (fun ℓ => fl (swapLoan_lift ℓ_new ℓ_old ℓ))
        (v.substLoan ℓ_new ℓ_old) v_llbc hv S_sym := by
  induction v generalizing fb fl v_llbc hv with
  | lit _ | rawPtr _ _ _ =>
    dsimp only [Val.substLoan, OwnValLoanFrac]; iintro %⟨h1, h2, h3, h4⟩
    ipureintro; exact ⟨h1, h2, by rw [h3]; rfl, by rw [h4]; rfl⟩
  | ignored _ =>
    dsimp only [Val.substLoan, OwnValLoanFrac]; iintro %⟨h1, h2, h3, h4, h5, h6⟩
    ipureintro; exact ⟨h1, h2, h3, h4, by rw [h5]; rfl, by rw [h6]; rfl⟩
  | sym _ _ =>
    dsimp only [Val.substLoan, OwnValLoanFrac]; iintro %⟨h1, h2, h3, h4, h5⟩
    ipureintro; exact ⟨h1, h2, h3, by rw [h4]; rfl, by rw [h5]; rfl⟩
  | symB _ _ =>
    dsimp only [Val.substLoan, OwnValLoanFrac]
    iintro ⟨%shrOrig, %⟨h1, h2, h3, h4, h5, h6, h7⟩⟩
    iexists shrOrig; ipureintro
    exact ⟨h1, h2, h3, h4, h5, by rw [h6]; rfl, by rw [h7]; rfl⟩
  | bot _ =>
    dsimp only [Val.substLoan, OwnValLoanFrac]; iintro ⟨%τ', %⟨h1, h2, h3, h4⟩⟩
    iexists τ'; ipureintro; exact ⟨h1, h2, by rw [h3]; rfl, by rw [h4]; rfl⟩
  | loanMut ℓ τ =>
    have hne : ℓ ≠ ℓ_new := fun he => by subst he; simp [Val.containsLoan] at hno
    dsimp only [Val.substLoan, OwnValLoanFrac]; rw [swapLoan_subst_self_lift hne]
    iintro ⟨%τ', %⟨h1, h2, h3, h4⟩⟩; iexists τ'; rw [swapLoan_involutive_lift]
    ipureintro; exact ⟨h1, h2, by rw [h3]; rfl, by rw [h4]; rfl⟩
  | pair v₀ v₁ ih₀ ih₁ =>
    simp only [Val.containsLoan, Bool.or_eq_false_iff] at hno
    dsimp only [Val.substLoan, OwnValLoanFrac]
    iintro ⟨%vl₀, %vl₁, %hv₀, %hv₁, %fb₀, %fb₁, %fl₀, %fl₁, %⟨h1, h2, h3, h4⟩, H₀, H₁⟩
    iexists vl₀, vl₁, hv₀, hv₁,
      (fun ℓ => fb₀ (swapLoan_lift ℓ_new ℓ_old ℓ)), (fun ℓ => fb₁ (swapLoan_lift ℓ_new ℓ_old ℓ)),
      (fun ℓ => fl₀ (swapLoan_lift ℓ_new ℓ_old ℓ)), (fun ℓ => fl₁ (swapLoan_lift ℓ_new ℓ_old ℓ))
    isplitl []; · ipureintro; exact ⟨h1, h2, by rw [h3]; rfl, by rw [h4]; rfl⟩
    · isplitl [H₀]; · iapply (ih₀ hno.1); iexact H₀
      · iapply (ih₁ hno.2); iexact H₁
  | left v _ ih | right v _ ih =>
    dsimp only [Val.substLoan, OwnValLoanFrac]; iintro ⟨%vl, %τ', %hv', %h1, Hv⟩
    iexists vl, τ', hv'; isplitl []; · ipureintro; exact h1
    · iapply (ih hno); iexact Hv
  | borrowMut ℓ v ih =>
    simp only [Val.containsLoan, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hno
    dsimp only [Val.substLoan, OwnValLoanFrac]; rw [swapLoan_subst_self_lift hno.1.symm]
    iintro ⟨%vi, %h1, Hv⟩; iexists vi; rw [swapLoan_involutive_lift]
    isplitl []; · ipureintro; exact h1
    · iapply (ih hno.2); iexact Hv
  | loanShr ℓ v _ =>
    simp only [Val.containsLoan, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hno
    dsimp only [Val.substLoan, OwnValLoanFrac]; rw [swapLoan_subst_self_lift hno.1.symm]
    iintro ⟨%qk, %qo, %a, %vi, %fli, %⟨h1, h2, h3, h4⟩, Haddr, Hv⟩
    iexists qk, qo, a, vi, (fun ℓ' => fli (swapLoan_lift ℓ_new ℓ_old ℓ')); rw [swapLoan_involutive_lift]
    isplitl []
    · ipureintro; refine ⟨h1, h2, h3, ?_⟩
      rw [h4, ← swapLoan_single_lift ℓ_new ℓ_old ℓ qo.toShrFrac]; rfl
    · iframe Haddr; iapply (ownShrPayload_substLoan_lift hno.2); iexact Hv
  | borrowShr ℓ τ | borrowRes ℓ τ =>
    have hne : ℓ ≠ ℓ_new := fun he => by subst he; simp [Val.containsLoan] at hno
    dsimp only [Val.substLoan, OwnValLoanFrac]; rw [swapLoan_subst_self_lift hne]
    iintro ⟨%q, %a_pl, %u_pl, %hv_s, %⟨h1, h2, h3, h4, h5⟩, Hshr, Haddr⟩
    iexists q, a_pl, u_pl, hv_s; rw [swapLoan_involutive_lift]
    isplitl []
    · ipureintro; exact ⟨h1, h2, h3, by rw [h4, swapLoan_single_lift], by rw [h5]; rfl⟩
    · iframe Hshr Haddr

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem val_substLoan_allSymBs_lift (ℓ_new ℓ_old : Loan) (v : Val) :
    valAllSymBs (v.substLoan ℓ_new ℓ_old) = valAllSymBs v := by
  induction v <;> simp [Val.substLoan, valAllSymBs, *]

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem absProj_substLoan_projLoansData_lift (ℓ_new ℓ_old : Loan) (ps : List AbsProj) :
    (ps.map (AbsProj.substLoan ℓ_new ℓ_old)).filterMap AbsProj.projLoansSlotData? =
      ps.filterMap AbsProj.projLoansSlotData? := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    cases p <;> simp only [List.map_cons, List.filterMap_cons, AbsProj.substLoan,
      AbsProj.projLoansSlotData?, ih]

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem absProj_substLoan_projBorrowsData_lift (ℓ_new ℓ_old : Loan) (ps : List AbsProj) :
    (ps.map (AbsProj.substLoan ℓ_new ℓ_old)).filterMap AbsProj.projBorrowsSlotData? =
      ps.filterMap AbsProj.projBorrowsSlotData? := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    cases p <;> simp only [List.map_cons, List.filterMap_cons, AbsProj.substLoan,
      AbsProj.projBorrowsSlotData?, ih]

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem absProjShrInputs_substLoan_lift (γt : LLBC.ThreadId) (S_sym : SymCtx)
    (ℓ_new ℓ_old : Loan) (ps : List AbsProj) :
    absProjShrInputs (GF := GF) γt S_sym (ps.map (AbsProj.substLoan ℓ_new ℓ_old)) =
      absProjShrInputs γt S_sym ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih => cases p <;> simp [AbsProj.substLoan, absProjShrInputs, ih]

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem absProjShrOutputs_substLoan_lift (γt : LLBC.ThreadId) (S_sym : SymCtx)
    (ℓ_new ℓ_old : Loan) (ps : List AbsProj) :
    absProjShrOutputs (GF := GF) γt S_sym (ps.map (AbsProj.substLoan ℓ_new ℓ_old)) =
      absProjShrOutputs γt S_sym ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih => cases p <;> simp [AbsProj.substLoan, absProjShrOutputs, ih]

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem absProjMutInputs_substLoan_lift (γt : LLBC.ThreadId) (S_sym : SymCtx)
    (ℓ_new ℓ_old : Loan) :
    ∀ (ps : List AbsProj) (hvs : List DataVal),
      absProjMutInputs (GF := GF) γt S_sym (ps.map (AbsProj.substLoan ℓ_new ℓ_old)) hvs =
        absProjMutInputs γt S_sym ps hvs
  | [], _ => rfl
  | .projLoans σ τ R :: ps, hvs => by
    change (match giveBackDataTy? R τ with
      | some _ => match hvs with | hv :: hvs' => iprop(projMutAtom γt S_sym σ τ R hv ∗ absProjMutInputs γt S_sym (ps.map (AbsProj.substLoan ℓ_new ℓ_old)) hvs') | [] => iprop(False)
      | none => absProjMutInputs γt S_sym (ps.map (AbsProj.substLoan ℓ_new ℓ_old)) hvs) =
      (match giveBackDataTy? R τ with
      | some _ => match hvs with | hv :: hvs' => iprop(projMutAtom γt S_sym σ τ R hv ∗ absProjMutInputs γt S_sym ps hvs') | [] => iprop(False)
      | none => absProjMutInputs γt S_sym ps hvs)
    cases giveBackDataTy? R τ
    · exact absProjMutInputs_substLoan_lift γt S_sym ℓ_new ℓ_old ps hvs
    · cases hvs with
      | nil => rfl
      | cons _ hs =>
        dsimp only
        rw [absProjMutInputs_substLoan_lift γt S_sym ℓ_new ℓ_old ps hs]
  | .projBorrows _ _ _ :: ps, hvs | .pendingProjLoans _ _ _ :: ps, hvs
  | .pendingProjBorrows _ _ _ :: ps, hvs =>
    absProjMutInputs_substLoan_lift γt S_sym ℓ_new ℓ_old ps hvs

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem absProjMutOutputs_substLoan_lift (γt : LLBC.ThreadId) (S_sym : SymCtx)
    (ℓ_new ℓ_old : Loan) :
    ∀ (ps : List AbsProj) (hvs : List DataVal),
      absProjMutOutputs (GF := GF) γt S_sym (ps.map (AbsProj.substLoan ℓ_new ℓ_old)) hvs =
        absProjMutOutputs γt S_sym ps hvs
  | [], _ => rfl
  | .projBorrows σ τ R :: ps, hvs => by
    change (match giveBackDataTy? R τ with
      | some _ => match hvs with | hv :: hvs' => iprop(projMutAtom γt S_sym σ τ R hv ∗ absProjMutOutputs γt S_sym (ps.map (AbsProj.substLoan ℓ_new ℓ_old)) hvs') | [] => iprop(False)
      | none => absProjMutOutputs γt S_sym (ps.map (AbsProj.substLoan ℓ_new ℓ_old)) hvs) =
      (match giveBackDataTy? R τ with
      | some _ => match hvs with | hv :: hvs' => iprop(projMutAtom γt S_sym σ τ R hv ∗ absProjMutOutputs γt S_sym ps hvs') | [] => iprop(False)
      | none => absProjMutOutputs γt S_sym ps hvs)
    cases giveBackDataTy? R τ
    · exact absProjMutOutputs_substLoan_lift γt S_sym ℓ_new ℓ_old ps hvs
    · cases hvs with
      | nil => rfl
      | cons _ hs =>
        dsimp only
        rw [absProjMutOutputs_substLoan_lift γt S_sym ℓ_new ℓ_old ps hs]
  | .projLoans _ _ _ :: ps, hvs | .pendingProjLoans _ _ _ :: ps, hvs
  | .pendingProjBorrows _ _ _ :: ps, hvs =>
    absProjMutOutputs_substLoan_lift γt S_sym ℓ_new ℓ_old ps hvs

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem regionAbs_substLoan_props_lift (ℓ_new ℓ_old : Loan) {A : RegionAbs}
    (hno : ∀ v ∈ A.vals, v.containsLoan ℓ_new = Bool.false) :
    regionAbsLoanMutTys (A.substLoan ℓ_new ℓ_old) =
      (regionAbsLoanMutTys A).map (fun p => (swapLoan_lift ℓ_new ℓ_old p.1, p.2)) ∧
    regionAbsBorrowMutTys (A.substLoan ℓ_new ℓ_old) =
      (regionAbsBorrowMutTys A).map (fun p => (swapLoan_lift ℓ_new ℓ_old p.1, p.2)) ∧
    (∀ ℓ, (A.substLoan ℓ_new ℓ_old).containsBorrowShrRes ℓ =
      A.containsBorrowShrRes (swapLoan_lift ℓ_new ℓ_old ℓ)) ∧
    (∀ ℓ, (A.substLoan ℓ_new ℓ_old).containsLoanShr ℓ =
      A.containsLoanShr (swapLoan_lift ℓ_new ℓ_old ℓ)) := by
  rcases A with ⟨absId, regions, vals, projs, waitsOn, edgeOutTys, noPureShr⟩
  dsimp only [regionAbsLoanMutTys, regionAbsBorrowMutTys, RegionAbs.substLoan,
    RegionAbs.containsBorrowShrRes, RegionAbs.containsLoanShr] at hno ⊢
  induction vals with
  | nil => simp
  | cons v vs ih =>
    simp only [List.mem_cons, forall_eq_or_imp] at hno
    obtain ⟨h1, h2, h3, h4⟩ := val_substLoan_props_lift ℓ_new ℓ_old hno.1
    obtain ⟨ih1, ih2, ih3, ih4⟩ := ih hno.2
    exact ⟨by simp [h1, ih1], by simp [h2, ih2], fun ℓ => by simp [h3 ℓ, ih3 ℓ],
      fun ℓ => by simp [h4.1 ℓ, ih4 ℓ]⟩

private theorem regionAbs_containsTopBorrowShrRes_substLoan_lift (ℓ_new ℓ_old : Loan) {A : RegionAbs}
    (hno : ∀ v ∈ A.vals, v.containsLoan ℓ_new = Bool.false) :
    ∀ ℓ, (A.substLoan ℓ_new ℓ_old).containsTopBorrowShrRes ℓ =
      A.containsTopBorrowShrRes (swapLoan_lift ℓ_new ℓ_old ℓ) := by
  intro ℓ
  simp only [RegionAbs.containsTopBorrowShrRes, RegionAbs.substLoan, List.any_map]
  rw [Bool.eq_iff_iff, List.any_eq_true, List.any_eq_true]
  constructor
  · rintro ⟨v, hv, hc⟩
    exact ⟨v, hv, (val_containsTopBorrowShrRes_substLoan_lift ℓ_new ℓ_old (hno v hv) ℓ).symm.trans hc⟩
  · rintro ⟨v, hv, hc⟩
    exact ⟨v, hv, (val_containsTopBorrowShrRes_substLoan_lift ℓ_new ℓ_old (hno v hv) ℓ).trans hc⟩

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem foldEnvFrac_map_subst_lift {env : Env} (g : Val → Val) (fracs : Ident → FracMap) (σ : Loan → Loan) :
    foldEnvFrac (Iris.Std.PartialMap.map (M := LLBCSharp.StateF) g env) (fun id ℓ => fracs id (σ ℓ)) =
      fun ℓ => foldEnvFrac env fracs (σ ℓ) := by
  dsimp only [foldEnvFrac]
  have hperm := Iris.Std.LawfulFiniteMap.toList_map (M := LLBCSharp.StateF) (f := g) (m := env)
  refine (foldr_fracMap_perm (fun p => fun ℓ => fracs p.1 (σ ℓ)) hperm).trans ?_
  change List.foldr (fun p acc => FracMap.add (fun ℓ => fracs p.1 (σ ℓ)) acc) FracMap.empty
      (List.map (fun kv => (kv.1, g kv.2)) (Iris.Std.LawfulFiniteMap.toList (M := LLBCSharp.StateF) env)) =
    fun ℓ => List.foldr (fun p acc => FracMap.add (fracs p.1) acc) FracMap.empty
      (Iris.Std.LawfulFiniteMap.toList (M := LLBCSharp.StateF) env) (σ ℓ)
  induction (Iris.Std.LawfulFiniteMap.toList (M := LLBCSharp.StateF) env) with
  | nil => rfl
  | cons p ps ih => simp only [List.map_cons, List.foldr_cons]; rw [ih]; rfl

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem foldAbsFrac_substLoan_lift (abs : List RegionAbs) (ℓ_new ℓ_old : Loan)
    (fracs : AbsId → FracMap) :
    foldAbsFrac (abs.map (RegionAbs.substLoan ℓ_new ℓ_old)) (fun a ℓ => fracs a (swapLoan_lift ℓ_new ℓ_old ℓ)) =
      fun ℓ => foldAbsFrac abs fracs (swapLoan_lift ℓ_new ℓ_old ℓ) := by
  induction abs with
  | nil => rfl
  | cons A abs ih => simp only [List.map_cons, foldAbsFrac_cons, RegionAbs.substLoan]; rw [ih]; rfl

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem valMatchesLLBCShr_substLoan_lift {L : Loan → LLBC.Loan} {S : ShrCtx} {ρ : DataEnv}
    {S_sym : SymCtx} {ℓ_new ℓ_old : Loan} {v : Val} {v_llbc : LLBC.Val} {hv : DataVal}
    (hno : v.containsLoan ℓ_new = Bool.false) (hm : ValMatchesLLBCShr L S ρ v v_llbc hv S_sym) :
    ValMatchesLLBCShr (fun ℓ => L (swapLoan_lift ℓ_new ℓ_old ℓ)) (fun ℓ => S (swapLoan_lift ℓ_new ℓ_old ℓ)) ρ
      (v.substLoan ℓ_new ℓ_old) v_llbc hv S_sym := by
  induction v generalizing v_llbc hv with
  | lit _ | rawPtr _ _ _ | bot _ | sym _ _ | symB _ _ | ignored _ => exact hm
  | loanMut ℓ _ =>
    have hne : ℓ ≠ ℓ_new := fun he => by subst he; simp [Val.containsLoan] at hno
    rcases hm with ⟨τ', rfl, hsz⟩
    dsimp only [Val.substLoan, ValMatchesLLBCShr]; rw [swapLoan_subst_self_lift hne, swapLoan_involutive_lift]
    exact ⟨τ', rfl, hsz⟩
  | pair _ _ ih₀ ih₁ =>
    simp only [Val.containsLoan, Bool.or_eq_false_iff] at hno
    rcases hm with ⟨u₀, u₁, h₀, h₁, rfl, rfl, hm₀, hm₁⟩
    exact ⟨u₀, u₁, h₀, h₁, rfl, rfl, ih₀ hno.1 hm₀, ih₁ hno.2 hm₁⟩
  | left _ _ ih =>
    rcases hm with ⟨u₀, τ', h₀, rfl, hsz, rfl, hm₀⟩
    exact ⟨u₀, τ', h₀, rfl, hsz, rfl, ih hno hm₀⟩
  | right _ _ ih =>
    rcases hm with ⟨u₀, τ', h₀, rfl, hsz, rfl, hm₀⟩
    exact ⟨u₀, τ', h₀, rfl, hsz, rfl, ih hno hm₀⟩
  | borrowMut ℓ _ ih =>
    simp only [Val.containsLoan, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hno
    rcases hm with ⟨u₀, rfl, hm₀⟩
    dsimp only [Val.substLoan, ValMatchesLLBCShr]; rw [swapLoan_subst_self_lift hno.1.symm, swapLoan_involutive_lift]
    exact ⟨u₀, rfl, ih hno.2 hm₀⟩
  | loanShr ℓ _ ih =>
    simp only [Val.containsLoan, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hno
    rcases hm with ⟨hS, hm₀⟩
    dsimp only [Val.substLoan, ValMatchesLLBCShr]; rw [swapLoan_subst_self_lift hno.1.symm, swapLoan_involutive_lift]
    exact ⟨hS, ih hno.2 hm₀⟩
  | borrowShr ℓ _ =>
    have hne : ℓ ≠ ℓ_new := fun he => by subst he; simp [Val.containsLoan] at hno
    rcases hm with ⟨u_pl, rfl, hS⟩
    dsimp only [Val.substLoan, ValMatchesLLBCShr]; rw [swapLoan_subst_self_lift hne, swapLoan_involutive_lift]
    exact ⟨u_pl, rfl, hS⟩
  | borrowRes ℓ _ =>
    have hne : ℓ ≠ ℓ_new := fun he => by subst he; simp [Val.containsLoan] at hno
    rcases hm with ⟨u_pl, rfl, hS⟩
    dsimp only [Val.substLoan, ValMatchesLLBCShr]; rw [swapLoan_subst_self_lift hne, swapLoan_involutive_lift]
    exact ⟨u_pl, rfl, hS⟩

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem state_findSharedLoanVal?_substLoan_lift {Ω : State} {ℓ_new ℓ_old : Loan}
    (hfresh : Ω.FreshLoan ℓ_new) (hu : Ω.UniqueLoanShr) (hu' : (Ω.substLoan ℓ_new ℓ_old).UniqueLoanShr) :
    ∀ ℓ, (Ω.substLoan ℓ_new ℓ_old).findSharedLoanVal? ℓ =
      (Ω.findSharedLoanVal? (swapLoan_lift ℓ_new ℓ_old ℓ)).map (Val.substLoan ℓ_new ℓ_old) := by
  intro ℓ; apply Option.ext; intro w; rw [State.findSharedLoanVal?_eq_some_iff (hu' ℓ)]
  simp only [Option.map_eq_some_iff, State.findSharedLoanVal?_eq_some_iff (hu (swapLoan_lift ℓ_new ℓ_old ℓ))]
  constructor
  · rintro (⟨id, z, hg, hfz⟩ | ⟨A, hA, z, hz, hfz⟩)
    · rw [State.substLoan_apply, Option.map_eq_some_iff] at hg
      rcases hg with ⟨z₀, hg₀, rfl⟩
      rw [(val_substLoan_props_lift ℓ_new ℓ_old (val_containsLoan_false_of_fresh_lift hfresh hg₀)).2.2.2.2.1,
        Option.map_eq_some_iff] at hfz
      rcases hfz with ⟨w₀, hfw₀, rfl⟩
      exact ⟨w₀, .inl ⟨id, z₀, hg₀, hfw₀⟩, rfl⟩
    · simp only [State.substLoan, List.mem_map] at hA
      rcases hA with ⟨A₀, hA₀, rfl⟩; simp only [RegionAbs.substLoan, List.mem_map] at hz
      rcases hz with ⟨z₀, hz₀, rfl⟩
      rw [(val_substLoan_props_lift ℓ_new ℓ_old (absVal_containsLoan_false_of_fresh_lift hfresh hA₀ hz₀)).2.2.2.2.1,
        Option.map_eq_some_iff] at hfz
      rcases hfz with ⟨w₀, hfw₀, rfl⟩
      exact ⟨w₀, .inr ⟨A₀, hA₀, z₀, hz₀, hfw₀⟩, rfl⟩
  · rintro ⟨w₀, (⟨id, z₀, hg₀, hfw₀⟩ | ⟨A₀, hA₀, z₀, hz₀, hfw₀⟩), rfl⟩
    · refine .inl ⟨id, z₀.substLoan ℓ_new ℓ_old, by rw [State.substLoan_apply, hg₀]; rfl, ?_⟩
      rw [(val_substLoan_props_lift ℓ_new ℓ_old (val_containsLoan_false_of_fresh_lift hfresh hg₀)).2.2.2.2.1, hfw₀]; rfl
    · refine .inr ⟨A₀.substLoan ℓ_new ℓ_old, List.mem_map.mpr ⟨A₀, hA₀, rfl⟩, z₀.substLoan ℓ_new ℓ_old,
        List.mem_map.mpr ⟨z₀, hz₀, rfl⟩, ?_⟩
      rw [(val_substLoan_props_lift ℓ_new ℓ_old (absVal_containsLoan_false_of_fresh_lift hfresh hA₀ hz₀)).2.2.2.2.1, hfw₀]; rfl

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem containsLoan_of_findSharedLoan?_lift {u w : Val} {ℓ ℓ' : Loan}
    (hf : u.findSharedLoan? ℓ = some w) (hc : w.containsLoan ℓ' = Bool.true) :
    u.containsLoan ℓ' = Bool.true := by
  induction u with
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | symB _ _ | ignored _ => cases hf
  | left _ _ ih | right _ _ ih => exact ih hf
  | borrowMut ℓ₀ _ ih => simp [Val.containsLoan, ih hf]
  | loanShr ℓ₀ z ih =>
    simp only [Val.findSharedLoan?] at hf; split at hf
    · cases hf; simp [Val.containsLoan, hc]
    · simp [Val.containsLoan, ih hf]
  | pair z₀ z₁ ih₀ ih₁ =>
    simp only [Val.findSharedLoan?] at hf
    cases h₀ : z₀.findSharedLoan? ℓ with
    | some _ => rw [h₀] at hf; cases hf; simp [Val.containsLoan, ih₀ h₀]
    | none => rw [h₀] at hf; simp [Val.containsLoan, ih₁ hf]

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem evalVal_substLoan_lift {Ω : State} {ρ : DataEnv} {ℓ_new ℓ_old : Loan}
    (hfresh : Ω.FreshLoan ℓ_new) (hu : Ω.UniqueLoanShr) (hu' : (Ω.substLoan ℓ_new ℓ_old).UniqueLoanShr)
    {z : Val} (hno : z.containsLoan ℓ_new = Bool.false) {hv? : Option DataVal}
    (hev : EvalValData Ω ρ z hv?) :
    EvalValData (Ω.substLoan ℓ_new ℓ_old) ρ (z.substLoan ℓ_new ℓ_old) hv? := by
  induction hev with
  | lit l => exact .lit l
  | rawPtr bi off τ => exact .rawPtr bi off τ
  | sym σ τ => exact .sym σ τ
  | symB σ τ => exact .symB σ τ
  | bot τ => exact .bot τ
  | loanMut ℓ τ => exact .loanMut _ τ
  | ignored τ => exact .ignored τ
  | left _ _ ih => exact .left _ (ih hno)
  | right _ _ ih => exact .right _ (ih hno)
  | pair _ _ ih₀ ih₁ =>
    simp only [Val.containsLoan, Bool.or_eq_false_iff] at hno
    exact .pair (ih₀ hno.1) (ih₁ hno.2)
  | borrowMut _ _ ih =>
    simp only [Val.containsLoan, Bool.or_eq_false_iff] at hno
    exact .borrowMut _ (ih hno.2)
  | loanShr _ _ ih =>
    simp only [Val.containsLoan, Bool.or_eq_false_iff] at hno
    exact .loanShr _ (ih hno.2)
  | @borrowShr ℓ τ w _ hfw hew ih =>
    have hne : ℓ ≠ ℓ_new := fun he => by subst he; simp [Val.containsLoan] at hno
    have hfw' : (Ω.substLoan ℓ_new ℓ_old).findSharedLoanVal? (if ℓ == ℓ_old then ℓ_new else ℓ) =
        some (w.substLoan ℓ_new ℓ_old) := by
      rw [swapLoan_subst_self_lift hne, state_findSharedLoanVal?_substLoan_lift hfresh hu hu',
        swapLoan_involutive_lift, hfw]; rfl
    exact .borrowShr τ hfw' (ih (Bool.eq_false_iff.mpr fun hc => by
      rcases (State.findSharedLoanVal?_eq_some_iff (hu ℓ)).mp hfw with ⟨id, u, hg, hfu⟩ | ⟨A, hA, u, hu_m, hfu⟩
      · exact hfresh (.inl ⟨id, u, hg, containsLoan_of_findSharedLoan?_lift hfu hc⟩)
      · exact hfresh (.inr ⟨A, hA, by simp [RegionAbs.containsLoan, RegionAbs.containsValsLoan]; exact .inl ⟨u, hu_m, containsLoan_of_findSharedLoan?_lift hfu hc⟩⟩)))
  | @borrowRes ℓ τ w _ hfw hew ih =>
    have hne : ℓ ≠ ℓ_new := fun he => by subst he; simp [Val.containsLoan] at hno
    have hfw' : (Ω.substLoan ℓ_new ℓ_old).findSharedLoanVal? (if ℓ == ℓ_old then ℓ_new else ℓ) =
        some (w.substLoan ℓ_new ℓ_old) := by
      rw [swapLoan_subst_self_lift hne, state_findSharedLoanVal?_substLoan_lift hfresh hu hu',
        swapLoan_involutive_lift, hfw]; rfl
    exact .borrowRes τ hfw' (ih (Bool.eq_false_iff.mpr fun hc => by
      rcases (State.findSharedLoanVal?_eq_some_iff (hu ℓ)).mp hfw with ⟨id, u, hg, hfu⟩ | ⟨A, hA, u, hu_m, hfu⟩
      · exact hfresh (.inl ⟨id, u, hg, containsLoan_of_findSharedLoan?_lift hfu hc⟩)
      · exact hfresh (.inr ⟨A, hA, by simp [RegionAbs.containsLoan, RegionAbs.containsValsLoan]; exact .inl ⟨u, hu_m, containsLoan_of_findSharedLoan?_lift hfu hc⟩⟩)))

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem val_substLoan_loan_ne_lift {ℓ_new ℓ_old ℓ : Loan} (hne₁ : ℓ ≠ ℓ_new) (hne₂ : ℓ ≠ ℓ_old)
    (v : Val) :
    (v.substLoan ℓ_new ℓ_old).containsLoan ℓ = v.containsLoan ℓ ∧
    (v.substLoan ℓ_new ℓ_old).containsLoanMut ℓ = v.containsLoanMut ℓ := by
  have hb₁ : (ℓ == ℓ_new) = Bool.false := beq_false_of_ne hne₁
  have hb₂ : (ℓ == ℓ_old) = Bool.false := beq_false_of_ne hne₂
  induction v with
  | lit _ | rawPtr _ _ _ | bot _ | sym _ _ | symB _ _ | ignored _ =>
    simp [Val.substLoan, Val.containsLoan, Val.containsLoanMut]
  | loanMut ℓ' _ | borrowShr ℓ' _ | borrowRes ℓ' _ =>
    by_cases h : ℓ' = ℓ_old
    · subst h; simp [Val.substLoan, Val.containsLoan, Val.containsLoanMut, hb₁, hb₂]
    · simp [Val.substLoan, Val.containsLoan, Val.containsLoanMut, h]
  | borrowMut ℓ' z ih | loanShr ℓ' z ih =>
    by_cases h : ℓ' = ℓ_old
    · subst h; simp [Val.substLoan, Val.containsLoan, Val.containsLoanMut, hb₁, hb₂, ih.1, ih.2]
    · simp [Val.substLoan, Val.containsLoan, Val.containsLoanMut, h, ih.1, ih.2]
  | left z _ ih | right z _ ih =>
    exact ih
  | pair z₀ z₁ ih₀ ih₁ =>
    simp [Val.substLoan, Val.containsLoan, Val.containsLoanMut, ih₀.1, ih₀.2, ih₁.1, ih₁.2]

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem findSome?_append_eq_of_eq_lift {α β : Type} (f : α → Option β)
    (t₀ : List α) {t₁ t₂ : List α} (h : t₁.findSome? f = t₂.findSome? f) :
    (t₀ ++ t₁).findSome? f = (t₀ ++ t₂).findSome? f := by
  induction t₀ with
  | nil => exact h
  | cons p ps ih =>
    simp only [List.cons_append, List.findSome?_cons]
    cases f p <;> simp [ih]

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem lookupSlotDataVal_append_congr_right_lift
    (t₀ : List ((SlotKey × DataTy) × DataVal))
    {t₁ t₂ : List ((SlotKey × DataTy) × DataVal)}
    {k : SlotKey × DataTy}
    (h : t₁.findSome? (fun x => if x.1 == k then some x.2 else none) =
      t₂.findSome? (fun x => if x.1 == k then some x.2 else none)) :
    lookupSlotDataVal (t₀ ++ t₁) k = lookupSlotDataVal (t₀ ++ t₂) k := by
  dsimp only [lookupSlotDataVal]
  rw [findSome?_append_eq_of_eq_lift _ t₀ h]

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem findSome?_zip_forall₂_lift {k : SlotKey × DataTy}
    {xs' xs : List (SlotKey × DataTy)} {hvs : List DataVal}
    (hfor : List.Forall₂ (fun x y => x = k ∨ y = k → x = y) xs' xs)
    (hlen : xs.length = hvs.length) :
    (xs'.zip hvs).findSome? (fun x => if x.1 == k then some x.2 else none) =
      (xs.zip hvs).findSome? (fun x => if x.1 == k then some x.2 else none) := by
  induction hfor generalizing hvs with
  | nil => rfl
  | @cons x y xs' xs hxy _ ih =>
    cases hvs with
    | nil => cases hlen
    | cons hv hvs =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      simp only [List.zip_cons_cons, List.findSome?_cons]
      by_cases hxk : x = k
      · have heq : x = y := hxy (.inl hxk)
        subst heq; simp [hxk]
      · by_cases hyk : y = k
        · have heq : x = y := hxy (.inr hyk)
          subst heq; exact absurd hyk hxk
        · have ih' := ih hlen
          rw [beq_false_of_ne hxk, beq_false_of_ne hyk]
          exact ih'

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private def slotKey_substLoan_lift (ℓ_new ℓ_old : Loan) : SlotKey → SlotKey
  | .pending ℓ R => .pending (if ℓ == ℓ_old then ℓ_new else ℓ) R
  | k => k

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem swapLoan_lift_subst_eq_self {ℓ_new ℓ_old ℓ : Loan} (hne : ℓ ≠ ℓ_new) :
    swapLoan_lift ℓ_new ℓ_old (if ℓ == ℓ_old then ℓ_new else ℓ) = ℓ := by
  rw [swapLoan_subst_self_lift hne, swapLoan_involutive_lift]

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem pendingProjLoansData_substLoan_lift (ℓ_new ℓ_old : Loan) (A : RegionAbs) :
    (A.substLoan ℓ_new ℓ_old).pendingProjLoansData =
      A.pendingProjLoansData.map (fun p => (slotKey_substLoan_lift ℓ_new ℓ_old p.1, p.2)) := by
  dsimp only [RegionAbs.substLoan, RegionAbs.pendingProjLoansData]
  suffices h : ∀ ps : List AbsProj,
      (ps.map (AbsProj.substLoan ℓ_new ℓ_old)).filterMap AbsProj.pendingProjLoansSlotData? =
        (ps.filterMap AbsProj.pendingProjLoansSlotData?).map
          (fun p => (slotKey_substLoan_lift ℓ_new ℓ_old p.1, p.2)) from h A.projs
  intro ps
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    cases p with
    | projLoans _ _ _ | projBorrows _ _ _ | pendingProjBorrows _ _ _ =>
      simp only [List.map_cons, AbsProj.substLoan, List.filterMap, AbsProj.pendingProjLoansSlotData?]
      exact ih
    | pendingProjLoans ℓ τ R =>
      simp only [List.map_cons, AbsProj.substLoan, List.filterMap, AbsProj.pendingProjLoansSlotData?]
      cases hgb : giveBackDataTy? R τ
      · simp only [Option.map_none] at *; exact ih
      · simp only [Option.map_some, List.map_cons, slotKey_substLoan_lift, ih]

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem pendingProjBorrowsData_substLoan_lift (ℓ_new ℓ_old : Loan) (A : RegionAbs) :
    (A.substLoan ℓ_new ℓ_old).pendingProjBorrowsData =
      A.pendingProjBorrowsData.map (fun p => (slotKey_substLoan_lift ℓ_new ℓ_old p.1, p.2)) := by
  dsimp only [RegionAbs.substLoan, RegionAbs.pendingProjBorrowsData]
  suffices h : ∀ ps : List AbsProj,
      (ps.map (AbsProj.substLoan ℓ_new ℓ_old)).filterMap AbsProj.pendingProjBorrowsSlotData? =
        (ps.filterMap AbsProj.pendingProjBorrowsSlotData?).map
          (fun p => (slotKey_substLoan_lift ℓ_new ℓ_old p.1, p.2)) from h A.projs
  intro ps
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    cases p with
    | projLoans _ _ _ | projBorrows _ _ _ | pendingProjLoans _ _ _ =>
      simp only [List.map_cons, AbsProj.substLoan, List.filterMap, AbsProj.pendingProjBorrowsSlotData?]
      exact ih
    | pendingProjBorrows ℓ τ R =>
      simp only [List.map_cons, AbsProj.substLoan, List.filterMap, AbsProj.pendingProjBorrowsSlotData?]
      cases hgb : giveBackDataTy? R τ
      · simp only [Option.map_none] at *; exact ih
      · simp only [Option.map_some, List.map_cons, slotKey_substLoan_lift, ih]

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem allInSlotData_forall₂_substLoan_lift (edgeChildTys : AbsId → AbsId → List DataTy)
    (ℓ_new ℓ_old : Loan) {A : RegionAbs}
    (hno_vals : ∀ v ∈ A.vals, v.containsLoan ℓ_new = Bool.false) :
    List.Forall₂ (fun x y => x.2 = y.2 ∧ (∀ pid cid i, x.1 = .childOut pid cid i ∨ y.1 = .childOut pid cid i → x = y))
      ((A.substLoan ℓ_new ℓ_old).allInSlotData edgeChildTys) (A.allInSlotData edgeChildTys) := by
  have hmut := (regionAbs_substLoan_props_lift ℓ_new ℓ_old hno_vals).1
  have hlm_eq : ∀ B : RegionAbs, B.loansMutData = (regionAbsLoanMutTys B).map (fun p => (p.1, eraseTyData p.2)) := by
    intro B; dsimp only [RegionAbs.loansMutData, regionAbsLoanMutTys]
    rw [List.map_flatMap]; congr 1; funext v
    induction v <;> simp [Val.activeLoansMutData, activeLoanMutTys, *]
  have hlm_for : List.Forall₂
      (fun (x y : SlotKey × DataTy) =>
        x.2 = y.2 ∧ (∀ pid cid i, x.1 = .childOut pid cid i ∨ y.1 = .childOut pid cid i → x = y))
      ((A.substLoan ℓ_new ℓ_old).loansMutData.map (fun (ℓ, τ) => (.loan ℓ, τ)))
      (A.loansMutData.map (fun (ℓ, τ) => (.loan ℓ, τ))) := by
    rw [hlm_eq, hlm_eq, hmut, List.map_map, List.map_map]
    induction (regionAbsLoanMutTys A) with
    | nil => exact .nil
    | cons p ps ih =>
      refine List.Forall₂.cons ⟨rfl, fun _ _ _ hc => ?_⟩ ih
      rcases hc with h | h <;> cases h
  have hpl_eq : (A.substLoan ℓ_new ℓ_old).projLoansData = A.projLoansData := by
    dsimp only [RegionAbs.projLoansData, RegionAbs.substLoan]
    exact absProj_substLoan_projLoansData_lift ℓ_new ℓ_old A.projs
  have hppl_for : List.Forall₂
      (fun (x y : SlotKey × DataTy) =>
        x.2 = y.2 ∧ (∀ pid cid i, x.1 = .childOut pid cid i ∨ y.1 = .childOut pid cid i → x = y))
      (A.substLoan ℓ_new ℓ_old).pendingProjLoansData A.pendingProjLoansData := by
    rw [pendingProjLoansData_substLoan_lift]
    have hpen : ∀ x ∈ A.pendingProjLoansData, ∃ ℓ R, x.1 = .pending ℓ R := fun x hx => by
      dsimp only [RegionAbs.pendingProjLoansData] at hx
      rcases List.mem_filterMap.mp hx with ⟨p, _, hp⟩
      cases p with
      | projLoans _ _ _ | projBorrows _ _ _ | pendingProjBorrows _ _ _ => cases hp
      | pendingProjLoans ℓ τ R =>
        simp only [AbsProj.pendingProjLoansSlotData?] at hp
        cases hgb : giveBackDataTy? R τ with
        | none => simp [hgb] at hp
        | some d =>
          simp only [hgb, Option.map_some, Option.some.injEq] at hp
          exact ⟨ℓ, R, hp ▸ rfl⟩
    generalize A.pendingProjLoansData = l at hpen ⊢
    induction l with
    | nil => exact .nil
    | cons x xs ih =>
      obtain ⟨ℓ, R, hx⟩ := hpen x List.mem_cons_self
      refine .cons ⟨rfl, fun _ _ _ hc => ?_⟩ (ih fun y hy => hpen y (List.mem_cons_of_mem _ hy))
      rcases hc with h | h <;> simp [hx, slotKey_substLoan_lift] at h
  have hch_eq : (A.substLoan ℓ_new ℓ_old).childOutSlotData edgeChildTys = A.childOutSlotData edgeChildTys := rfl
  have hrfl : ∀ l : List (SlotKey × DataTy),
      List.Forall₂ (fun (x y : SlotKey × DataTy) =>
        x.2 = y.2 ∧ (∀ pid cid i, x.1 = .childOut pid cid i ∨ y.1 = .childOut pid cid i → x = y)) l l := fun l => by
    induction l with
    | nil => exact .nil
    | cons x xs ih => exact .cons ⟨rfl, fun _ _ _ _ => rfl⟩ ih
  simp only [RegionAbs.allInSlotData, RegionAbs.inSlotData]
  refine List.Forall₂.append (List.Forall₂.append (List.Forall₂.append hlm_for ?_) hppl_for) ?_
  · rw [hpl_eq]; exact hrfl _
  · rw [hch_eq]; exact hrfl _

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem absMutLoanInputsNested_swap_lift {γt : LLBC.ThreadId} {L : Loan → LLBC.Loan}
    (σ : Loan → Loan) (hinv : ∀ ℓ, σ (σ ℓ) = ℓ) :
    ∀ (slots : List (Loan × Ty)) (hvs : List DataVal) (nestedIns : List (LLBC.Val × ShrList)),
      absMutLoanInputsNested (GF := GF) γt (fun ℓ => L (σ ℓ))
          (slots.map (fun p => (σ p.1, p.2))) hvs nestedIns =
        absMutLoanInputsNested γt L slots hvs nestedIns
  | [], [], [] => rfl
  | [], [], _ :: _ => rfl
  | [], _ :: _, _ => rfl
  | _ :: _, [], _ => rfl
  | (ℓ, τ) :: rest, hv :: hvs, nestedIns => by
    simp only [List.map_cons]
    dsimp only [absMutLoanInputsNested]
    rw [hinv ℓ]
    cases isNestedMutSlot τ
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [absMutLoanInputsNested_swap_lift σ hinv rest hvs nestedIns]
    · simp only [↓reduceIte]
      cases nestedIns with
      | nil => rfl
      | cons hd tl =>
        rcases hd with ⟨v_gb, shr_gb⟩
        dsimp only
        rw [absMutLoanInputsNested_swap_lift σ hinv rest hvs tl]

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem nestedResCtx_swapLoan_resBor (ctx : NestedResCtx GF) (ℓ_new ℓ_old ℓ : Loan)
    (v : LLBC.Val) (shr : ShrList) :
    (ctx.swapLoan ℓ_new ℓ_old).resBor ℓ v shr = ctx.resBor (swapLoan_lift ℓ_new ℓ_old ℓ) v shr := rfl

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem nestedResCtx_swapLoan_resLoan (ctx : NestedResCtx GF) (ℓ_new ℓ_old ℓ : Loan)
    (v : LLBC.Val) (shr : ShrList) (hv : DataVal) :
    (ctx.swapLoan ℓ_new ℓ_old).resLoan ℓ v shr hv = ctx.resLoan (swapLoan_lift ℓ_new ℓ_old ℓ) v shr hv := rfl

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem nestedResCtx_swapLoan_loanChildSlot (ctx : NestedResCtx GF) (ℓ_new ℓ_old ℓ : Loan) :
    (ctx.swapLoan ℓ_new ℓ_old).loanChildSlot? ℓ = ctx.loanChildSlot? (swapLoan_lift ℓ_new ℓ_old ℓ) := rfl

private theorem absNestedLoanResiduals_swap_lift (ctx : NestedResCtx GF) (ℓ_new ℓ_old : Loan) :
    ∀ (slots : List (Loan × Ty)) (hvs : List DataVal) (nestedIns : List (LLBC.Val × ShrList)),
      absNestedLoanResiduals (ctx.swapLoan ℓ_new ℓ_old)
          (slots.map (fun p => (swapLoan_lift ℓ_new ℓ_old p.1, p.2))) hvs nestedIns =
        absNestedLoanResiduals ctx slots hvs nestedIns
  | [], [], [] => rfl
  | [], [], _ :: _ => rfl
  | [], _ :: _, _ => rfl
  | _ :: _, [], _ => rfl
  | (ℓ, τ) :: rest, hv :: hvs, nestedIns => by
    simp only [List.map_cons]
    dsimp only [absNestedLoanResiduals]
    cases isNestedMutSlot τ
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact absNestedLoanResiduals_swap_lift ctx ℓ_new ℓ_old rest hvs nestedIns
    · simp only [↓reduceIte]
      cases nestedIns with
      | nil => rfl
      | cons hd tl =>
        dsimp only
        rw [nestedResCtx_swapLoan_resLoan, swapLoan_involutive_lift,
          absNestedLoanResiduals_swap_lift ctx ℓ_new ℓ_old rest hvs tl]

private theorem absMutBorrowOutputsNested_swap_lift {γt : LLBC.ThreadId} {L : Loan → LLBC.Loan}
    {ctx : NestedResCtx GF} {ℓ_new ℓ_old : Loan} :
    ∀ (slots : List (Loan × Ty)) (hvs : List DataVal),
      absMutBorrowOutputsNested (GF := GF) γt (fun ℓ => L (swapLoan_lift ℓ_new ℓ_old ℓ))
          (ctx.swapLoan ℓ_new ℓ_old)
          (slots.map (fun p => (swapLoan_lift ℓ_new ℓ_old p.1, p.2))) hvs =
        absMutBorrowOutputsNested (GF := GF) γt L ctx slots hvs
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | (ℓ, τ) :: rest, hv :: hvs => by
    have ih := absMutBorrowOutputsNested_swap_lift (γt := γt) (L := L)
      (ctx := ctx) (ℓ_new := ℓ_new) (ℓ_old := ℓ_old) rest hvs
    simp only [List.map_cons]
    dsimp only [absMutBorrowOutputsNested]
    rw [swapLoan_involutive_lift, ih]
    cases isNestedMutSlot τ
    · rfl
    · simp only [↓reduceIte, nestedResCtx_swapLoan_resBor, swapLoan_involutive_lift]

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem absPendingProjShrInputs_substLoan_lift (γt : LLBC.ThreadId) (ctx : NestedResCtx GF)
    (ℓ_new ℓ_old : Loan) (ps : List AbsProj)
    (hno : ∀ p ∈ ps, p.containsLoan ℓ_new = Bool.false) :
    absPendingProjShrInputs (GF := GF) γt (ctx.swapLoan ℓ_new ℓ_old)
        (ps.map (AbsProj.substLoan ℓ_new ℓ_old)) =
      absPendingProjShrInputs γt ctx ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    have ih' := ih (fun q hq => hno q (List.mem_cons_of_mem _ hq))
    cases p with
    | projLoans _ _ _ | projBorrows _ _ _ | pendingProjBorrows _ _ _ =>
      simp [AbsProj.substLoan, absPendingProjShrInputs, ih']
    | pendingProjLoans ℓ τ R =>
      have hne : ℓ ≠ ℓ_new := fun he => by
        subst he; have hc := hno (.pendingProjLoans ℓ τ R) List.mem_cons_self
        simp [AbsProj.containsLoan] at hc
      simp only [List.map_cons, AbsProj.substLoan, absPendingProjShrInputs, pendingProjLoanShrAtom,
        nestedResCtx_swapLoan_resBor, swapLoan_lift_subst_eq_self hne, ih']

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem absPendingProjShrOutputs_substLoan_lift (γt : LLBC.ThreadId) (M : CoPset)
    (ctx : NestedResCtx GF) (ℓ_new ℓ_old : Loan) (ps : List AbsProj)
    (hno : ∀ p ∈ ps, p.containsLoan ℓ_new = Bool.false) :
    absPendingProjShrOutputs (GF := GF) γt M (ctx.swapLoan ℓ_new ℓ_old)
        (ps.map (AbsProj.substLoan ℓ_new ℓ_old)) =
      absPendingProjShrOutputs γt M ctx ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    have ih' := ih (fun q hq => hno q (List.mem_cons_of_mem _ hq))
    cases p with
    | projLoans _ _ _ | projBorrows _ _ _ | pendingProjLoans _ _ _ =>
      simp [AbsProj.substLoan, absPendingProjShrOutputs, ih']
    | pendingProjBorrows ℓ τ R =>
      have hne : ℓ ≠ ℓ_new := fun he => by
        subst he; have hc := hno (.pendingProjBorrows ℓ τ R) List.mem_cons_self
        simp [AbsProj.containsLoan] at hc
      simp only [List.map_cons, AbsProj.substLoan, absPendingProjShrOutputs, pendingProjBorrowShrAtom,
        nestedResCtx_swapLoan_resLoan, swapLoan_lift_subst_eq_self hne, ih']

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem absPendingProjInputs_substLoan_lift (γt : LLBC.ThreadId) (ctx : NestedResCtx GF)
    (ℓ_new ℓ_old : Loan) :
    ∀ (ps : List AbsProj) (hvs : List DataVal),
      (∀ p ∈ ps, p.containsLoan ℓ_new = Bool.false) →
      absPendingProjInputs (GF := GF) γt (ctx.swapLoan ℓ_new ℓ_old)
          (ps.map (AbsProj.substLoan ℓ_new ℓ_old)) hvs =
        absPendingProjInputs γt ctx ps hvs
  | [], hvs, _ => by cases hvs <;> rfl
  | p :: ps, hvs, hno => by
    have htail : ∀ hvs', absPendingProjInputs (GF := GF) γt (ctx.swapLoan ℓ_new ℓ_old)
          (ps.map (AbsProj.substLoan ℓ_new ℓ_old)) hvs' =
        absPendingProjInputs γt ctx ps hvs' := fun hvs' =>
      absPendingProjInputs_substLoan_lift γt ctx ℓ_new ℓ_old ps hvs'
        (fun q hq => hno q (List.mem_cons_of_mem _ hq))
    cases p with
    | projLoans _ _ _ | projBorrows _ _ _ | pendingProjBorrows _ _ _ =>
      simp [AbsProj.substLoan, absPendingProjInputs, htail hvs]
    | pendingProjLoans ℓ τ R =>
      have hne : ℓ ≠ ℓ_new := fun he => by
        subst he; have hc := hno (.pendingProjLoans ℓ τ R) List.mem_cons_self
        simp [AbsProj.containsLoan] at hc
      simp only [List.map_cons, AbsProj.substLoan, absPendingProjInputs]
      cases giveBackDataTy? R τ
      · simp only [pendingProjLoanShrAtom, nestedResCtx_swapLoan_resBor,
          swapLoan_lift_subst_eq_self hne, htail hvs]
      · cases hvs with
        | nil => rfl
        | cons hv hvs' =>
          simp only [pendingProjLoanAtom, nestedResCtx_swapLoan_resBor,
            swapLoan_lift_subst_eq_self hne, htail hvs']

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem absPendingProjOutputs_substLoan_lift (γt : LLBC.ThreadId) (M : CoPset)
    (ctx : NestedResCtx GF) (inTable' inTable : List ((SlotKey × DataTy) × DataVal))
    (ℓ_new ℓ_old : Loan) :
    ∀ (ps : List AbsProj) (hvs : List DataVal),
      (∀ p ∈ ps, p.containsLoan ℓ_new = Bool.false) →
      (∀ ℓ τ, lookupPendingLoanInVal ctx inTable' ℓ τ = lookupPendingLoanInVal ctx inTable ℓ τ) →
      absPendingProjOutputs (GF := GF) γt M (ctx.swapLoan ℓ_new ℓ_old) inTable'
          (ps.map (AbsProj.substLoan ℓ_new ℓ_old)) hvs =
        absPendingProjOutputs γt M ctx inTable ps hvs
  | [], hvs, _, _ => by cases hvs <;> rfl
  | p :: ps, hvs, hno, hin => by
    have htail : ∀ hvs', absPendingProjOutputs (GF := GF) γt M (ctx.swapLoan ℓ_new ℓ_old) inTable'
          (ps.map (AbsProj.substLoan ℓ_new ℓ_old)) hvs' =
        absPendingProjOutputs γt M ctx inTable ps hvs' := fun hvs' =>
      absPendingProjOutputs_substLoan_lift γt M ctx inTable' inTable ℓ_new ℓ_old ps hvs'
        (fun q hq => hno q (List.mem_cons_of_mem _ hq)) hin
    cases p with
    | projLoans _ _ _ | projBorrows _ _ _ | pendingProjLoans _ _ _ =>
      simp [AbsProj.substLoan, absPendingProjOutputs, htail hvs]
    | pendingProjBorrows ℓ τ R =>
      have hne : ℓ ≠ ℓ_new := fun he => by
        subst he; have hc := hno (.pendingProjBorrows ℓ τ R) List.mem_cons_self
        simp [AbsProj.containsLoan] at hc
      simp only [List.map_cons, AbsProj.substLoan, absPendingProjOutputs]
      cases giveBackDataTy? R τ
      · simp only [pendingProjBorrowShrAtom, nestedResCtx_swapLoan_resLoan,
          swapLoan_lift_subst_eq_self hne, htail hvs]
      · cases hvs with
        | nil => rfl
        | cons hv hvs' =>
          have hlk : lookupPendingLoanInVal (ctx.swapLoan ℓ_new ℓ_old) inTable'
              (if ℓ == ℓ_old then ℓ_new else ℓ) τ =
              lookupPendingLoanInVal ctx inTable ℓ τ := by
            dsimp only [lookupPendingLoanInVal]
            rw [nestedResCtx_swapLoan_loanChildSlot, swapLoan_lift_subst_eq_self hne]
            exact hin ℓ τ
          simp only [pendingProjBorrowAtom, nestedResCtx_swapLoan_resLoan,
            swapLoan_lift_subst_eq_self hne, hlk, htail hvs']

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem absChildOutInputs_swapLoan_lift (ctx : NestedResCtx GF) (ℓ_new ℓ_old : Loan)
    (consId : AbsId) :
    ∀ (cids : List AbsId) (vals : List DataVal),
      absChildOutInputs (GF := GF) (ctx.swapLoan ℓ_new ℓ_old) consId cids vals =
        absChildOutInputs ctx consId cids vals
  | [], [] => rfl
  | [], _ :: _ => rfl
  | pid :: pids, vals => by
    dsimp only [absChildOutInputs]
    have hc : (ctx.swapLoan ℓ_new ℓ_old).edgeChildTys pid consId = ctx.edgeChildTys pid consId := rfl
    have hr : (ctx.swapLoan ℓ_new ℓ_old).remAbs pid consId = ctx.remAbs pid consId := rfl
    rw [hc, hr]
    split
    · rw [absChildOutInputs_swapLoan_lift ctx ℓ_new ℓ_old consId pids]
    · rfl

private theorem ownAbsEntryNested_substLoan_lift {γt : LLBC.ThreadId} {M : CoPset}
    {L : Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx} {ρ : SemEnv Eff}
    {ctx : NestedResCtx GF} {q_req f_out : FracMap} {ℓ_new ℓ_old : Loan} {A : RegionAbs}
    {extraOuts extraIn : List (AbsId × (List DataVal → IProp GF))}
    {extraShrOuts extraShrIn : List (AbsId × IProp GF)}
    (hno : A.containsLoan ℓ_new = Bool.false)
    (hloanChild : ∀ ℓ k, ctx.loanChildSlot? ℓ = some k → ∃ pid cid i, k = .childOut pid cid i) :
    OwnAbsEntryNested (GF := GF) γt M L S S_sym ρ ctx q_req f_out A extraOuts extraIn
        extraShrOuts extraShrIn ⊢
      OwnAbsEntryNested γt M (fun ℓ => L (swapLoan_lift ℓ_new ℓ_old ℓ))
        (fun ℓ => S (swapLoan_lift ℓ_new ℓ_old ℓ)) S_sym ρ (ctx.swapLoan ℓ_new ℓ_old)
        (fun ℓ => q_req (swapLoan_lift ℓ_new ℓ_old ℓ))
        (fun ℓ => f_out (swapLoan_lift ℓ_new ℓ_old ℓ))
        (A.substLoan ℓ_new ℓ_old) extraOuts extraIn extraShrOuts extraShrIn := by
  let σ := swapLoan_lift ℓ_new ℓ_old
  have hno_vals : ∀ v ∈ A.vals, v.containsLoan ℓ_new = Bool.false := fun v hv =>
    Bool.eq_false_iff.mpr fun hc => by
      have ht : A.containsLoan ℓ_new = Bool.true := by
        simp [RegionAbs.containsLoan, RegionAbs.containsValsLoan]; exact .inl ⟨v, hv, hc⟩
      rw [ht] at hno; cases hno
  have hno_projs : ∀ p ∈ A.projs, p.containsLoan ℓ_new = Bool.false := fun p hp =>
    Bool.eq_false_iff.mpr fun hc => by
      have ht : A.containsLoan ℓ_new = Bool.true := by
        simp [RegionAbs.containsLoan, RegionAbs.containsProjsLoan]; exact .inr ⟨p, hp, hc⟩
      rw [ht] at hno; cases hno
  obtain ⟨hmut, hbor, hbr, hls⟩ := regionAbs_substLoan_props_lift ℓ_new ℓ_old hno_vals
  have hbrTop := regionAbs_containsTopBorrowShrRes_substLoan_lift ℓ_new ℓ_old hno_vals
  have hmut_len : (A.substLoan ℓ_new ℓ_old).numLoansMut = A.numLoansMut := by
    rw [← regionAbsLoanMutTys_length, hmut, List.length_map, regionAbsLoanMutTys_length]
  have hbor_len : (A.substLoan ℓ_new ℓ_old).numBorrowsMut = A.numBorrowsMut := by
    rw [← regionAbsBorrowMutTys_length, hbor, List.length_map, regionAbsBorrowMutTys_length]
  have hnin : (A.substLoan ℓ_new ℓ_old).numInSlots = A.numInSlots := by
    rw [RegionAbs.numInSlots_eq, RegionAbs.numInSlots_eq, hmut_len]
    simp only [RegionAbs.substLoan, absProj_substLoan_projLoansData_lift]
  have hnout : (A.substLoan ℓ_new ℓ_old).numOutSlots = A.numOutSlots := by
    rw [RegionAbs.numOutSlots_eq, RegionAbs.numOutSlots_eq, hbor_len]
    simp only [RegionAbs.substLoan, absProj_substLoan_projBorrowsData_lift]
  have hppl_len : (A.substLoan ℓ_new ℓ_old).pendingProjLoansData.length = A.pendingProjLoansData.length := by
    rw [pendingProjLoansData_substLoan_lift, List.length_map]
  have hppb_len : (A.substLoan ℓ_new ℓ_old).pendingProjBorrowsData.length = A.pendingProjBorrowsData.length := by
    rw [pendingProjBorrowsData_substLoan_lift, List.length_map]
  have hfor := allInSlotData_forall₂_substLoan_lift ctx.edgeChildTys ℓ_new ℓ_old hno_vals
  have hall_in_len : ((A.substLoan ℓ_new ℓ_old).allInSlotData (ctx.swapLoan ℓ_new ℓ_old).edgeChildTys).length =
      (A.allInSlotData ctx.edgeChildTys).length := hfor.length_eq
  have hpb_eq : (A.substLoan ℓ_new ℓ_old).projBorrowsData = A.projBorrowsData := by
    dsimp only [RegionAbs.projBorrowsData, RegionAbs.substLoan]
    exact absProj_substLoan_projBorrowsData_lift ℓ_new ℓ_old A.projs
  have hpl_eq : (A.substLoan ℓ_new ℓ_old).projLoansData = A.projLoansData := by
    dsimp only [RegionAbs.projLoansData, RegionAbs.substLoan]
    exact absProj_substLoan_projLoansData_lift ℓ_new ℓ_old A.projs
  have hall_out_len : (A.substLoan ℓ_new ℓ_old).allOutSlotData.length = A.allOutSlotData.length := by
    have hnbm : (A.substLoan ℓ_new ℓ_old).numBorrowsMutI = A.numBorrowsMutI := hbor_len
    simp only [RegionAbs.allOutSlotData, RegionAbs.outSlotData, List.length_append, List.length_map,
      RegionAbs.borrowsMutData_length, hnbm, hpb_eq, hppb_len]
  have hpl_len : (A.substLoan ℓ_new ℓ_old).projLoansData.length = A.projLoansData.length := by
    rw [hpl_eq]
  have hwaits : (A.substLoan ℓ_new ℓ_old).waitsOn = A.waitsOn := rfl
  have habsId : (A.substLoan ℓ_new ℓ_old).absId = A.absId := rfl
  have hnoPure : (A.substLoan ℓ_new ℓ_old).noPureShr = A.noPureShr := rfl
  have hcons_eq : (ctx.swapLoan ℓ_new ℓ_old).consumers A.absId = ctx.consumers A.absId := rfl
  have hch_so_eq : absChildOutShrOutputs (GF := GF) (ctx.swapLoan ℓ_new ℓ_old) A.absId (ctx.consumers A.absId) =
      absChildOutShrOutputs ctx A.absId (ctx.consumers A.absId) := by
    induction (ctx.consumers A.absId) with
    | nil => rfl
    | cons _ _ ih => dsimp only [absChildOutShrOutputs]; rw [ih]; rfl
  have hisStatic : (A.substLoan ℓ_new ℓ_old).isStatic = A.isStatic := rfl
  dsimp only [OwnAbsEntryNested, InterpAbsNested]
  rw [hisStatic]
  cases hsA : A.isStatic <;> simp only [Bool.false_eq_true, ↓reduceIte]
  rotate_left
  · iintro ⟨#HagA, %v_back, %hvb, %hq, %hf, %hwfA, %heo, %hei, %heso, %hesi⟩
    isplitl []
    · iapply (TriplesAddrAgree.transfer fun ℓs p ℓ hT => by
        obtain ⟨z', hz', hT'⟩ := hT
        obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hz'
        obtain ⟨ℓs₀, ℓ₀, h₀, rfl, rfl⟩ := valShrTriples_substLoan z hT'
        have hns : ∀ ℓ', z.containsLoanShr ℓ' = Bool.true → ℓ' ≠ ℓ_new := fun ℓ' hc he => by
          subst he; have := hno_vals z hz; rw [Val.containsLoan_of_containsLoanShr hc] at this; cases this
        have hsw : ∀ ℓ', ℓ' ≠ ℓ_new → σ (if ℓ' == ℓ_old then ℓ_new else ℓ') = ℓ' := fun ℓ' hne => by
          by_cases ho : ℓ' = ℓ_old
          · subst ho; simp [σ, swapLoan_lift]
          · simp [σ, swapLoan_lift, ho, hne]
        refine ⟨ℓs₀, ℓ₀, ⟨z, hz, h₀⟩, ?_, ?_, ?_⟩
        · show L (σ _) = L ℓs₀; rw [hsw ℓs₀ (hns ℓs₀ (valShrTriples_containsLoanShr h₀).1)]
        · show L (σ _) = L ℓ₀; rw [hsw ℓ₀ (hns ℓ₀ (valShrTriples_containsLoanShr h₀).2)]
        · show S (σ _) = S ℓs₀; rw [hsw ℓs₀ (hns ℓs₀ (valShrTriples_containsLoanShr h₀).1)]) $$ HagA
    iexists v_back
    ipureintro
    obtain ⟨hpA, hwA, heA, hnA, hvA⟩ := (RegionAbs.staticWF_iff A).mp hwfA
    refine ⟨hvb, fun ℓ => hq _, fun ℓ => hf _,
      (RegionAbs.staticWF_iff _).mpr ⟨by simp [RegionAbs.substLoan, hpA], hwA, heA, hnA, fun v' hv' => by
        obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hv'
        rw [Val.isStaticAbsVal_substLoan]; exact hvA v hv⟩,
      heo, hei, heso, hesi⟩
  iintro ⟨#HagA, %v_back, %rawHeld, %appliedTable, %projShrHeld, %projMutHeld, %resHeld,
    ⟨%hvb, %hq, %hdisj, %hexIn⟩, Hraw, Hpsh, Hpmh, Hres, %hf, Hboth⟩
  isplitl []
  · iapply (TriplesAddrAgree.transfer fun ℓs p ℓ hT => by
      obtain ⟨z', hz', hT'⟩ := hT
      obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hz'
      obtain ⟨ℓs₀, ℓ₀, h₀, rfl, rfl⟩ := valShrTriples_substLoan z hT'
      have hns : ∀ ℓ', z.containsLoanShr ℓ' = Bool.true → ℓ' ≠ ℓ_new := fun ℓ' hc he => by
        subst he; have := hno_vals z hz; rw [Val.containsLoan_of_containsLoanShr hc] at this; cases this
      have hsw : ∀ ℓ', ℓ' ≠ ℓ_new → σ (if ℓ' == ℓ_old then ℓ_new else ℓ') = ℓ' := fun ℓ' hne => by
        by_cases ho : ℓ' = ℓ_old
        · subst ho; simp [σ, swapLoan_lift]
        · simp [σ, swapLoan_lift, ho, hne]
      refine ⟨ℓs₀, ℓ₀, ⟨z, hz, h₀⟩, ?_, ?_, ?_⟩
      · show L (σ _) = L ℓs₀; rw [hsw ℓs₀ (hns ℓs₀ (valShrTriples_containsLoanShr h₀).1)]
      · show L (σ _) = L ℓ₀; rw [hsw ℓ₀ (hns ℓ₀ (valShrTriples_containsLoanShr h₀).2)]
      · show S (σ _) = S ℓs₀; rw [hsw ℓs₀ (hns ℓs₀ (valShrTriples_containsLoanShr h₀).1)]) $$ HagA
  iexists v_back, rawHeld, appliedTable, projShrHeld, projMutHeld, resHeld
  isplitl []
  · ipureintro; refine ⟨hvb, fun ℓ hs => by rw [hls]; exact hq _ hs, hdisj, hexIn⟩
  iframe Hraw Hpsh Hpmh Hres
  rw [hall_in_len, hmut_len, hbor_len, hnin, hnout, hppl_len, hall_out_len, hpl_len, hwaits, habsId, hnoPure, hcons_eq]
  isplitl []; · ipureintro; exact fun ℓ => by rw [hbrTop]; exact hf _
  isplit
  · have hch_s_eq : absChildOutShrInputs (GF := GF) (ctx.swapLoan ℓ_new ℓ_old) A.absId A.waitsOn =
        absChildOutShrInputs ctx A.absId A.waitsOn := by
      induction A.waitsOn with
      | nil => rfl
      | cons _ _ ih => dsimp only [absChildOutShrInputs]; rw [ih]; rfl
    icases BI.and_elim_l $$ Hboth with Hrel
    iintro %hp %ls_in' ⟨%hnd', %hcov'⟩
    dsimp only [RegionAbs.substLoan]
    rw [shrTokBag_map_lift σ L S q_req ls_in', absProjShrInputs_substLoan_lift,
      absPendingProjShrInputs_substLoan_lift _ _ _ _ _ hno_projs, hch_s_eq]
    iintro Hshr' Hraw' Hpsh' Hpsi' Hpend_s Hch_s HexShrIn
    have hnd : (ls_in'.map σ).Nodup :=
      List.Pairwise.map σ (fun _ _ h he => h (swapLoan_inj_lift ℓ_new ℓ_old he)) hnd'
    have hcov : ∀ ℓ, (q_req ℓ).isSome = Bool.true → ℓ ∈ ls_in'.map σ := fun ℓ hs =>
      List.mem_map.mpr ⟨σ ℓ, hcov' (σ ℓ) (by dsimp only [σ]; rw [swapLoan_involutive_lift]; exact hs),
        swapLoan_involutive_lift _ _ _⟩
    imod Hrel $$ %hp %(ls_in'.map σ) %⟨hnd, hcov⟩ Hshr' Hraw' Hpsh' Hpsi' Hpend_s Hch_s HexShrIn with
      ⟨%ls_out, ⟨%hnd_o, %hcov_o⟩, Hshr_out, Hpso, Hpend_so, Hch_so, HexShrOut⟩
    imodintro; iexists (ls_out.map σ)
    isplitl []
    · ipureintro
      exact ⟨List.Pairwise.map σ (fun _ _ h he => h (swapLoan_inj_lift ℓ_new ℓ_old he)) hnd_o,
        fun ℓ hs => List.mem_map.mpr ⟨σ ℓ, hcov_o (σ ℓ) hs, swapLoan_involutive_lift _ _ _⟩⟩
    · rw [shrTokBag_map_lift σ L S f_out (ls_out.map σ)]
      have hmap2 : (ls_out.map σ).map σ = ls_out := by
        rw [List.map_map]; simp [Function.comp_def, σ, swapLoan_involutive_lift]
      rw [hmap2, absProjShrOutputs_substLoan_lift,
        absPendingProjShrOutputs_substLoan_lift _ _ _ _ _ _ hno_projs, hch_so_eq]
      iframe Hshr_out Hpso Hpend_so Hch_so HexShrOut
  · icases BI.and_elim_r $$ Hboth with Hfun
    iintro %allIns %nestedIns %Φ_panic %Ψ %ls_in' ⟨%hlen, %hnd', %hcov'⟩
      Hwp Hmut Hpmut Hpend Hch HchShr Hpm Hres HexIn HexShrIn Hshr' Hraw' Hpsh' Hpsi'
    have hnd : (ls_in'.map σ).Nodup :=
      List.Pairwise.map σ (fun _ _ h he => h (swapLoan_inj_lift ℓ_new ℓ_old he)) hnd'
    have hcov : ∀ ℓ, (q_req ℓ).isSome = Bool.true → ℓ ∈ ls_in'.map σ := fun ℓ hs =>
      List.mem_map.mpr ⟨σ ℓ, hcov' (σ ℓ) (by dsimp only [σ]; rw [swapLoan_involutive_lift]; exact hs),
        swapLoan_involutive_lift _ _ _⟩
    have hexIn_eq : extraInsEval (GF := GF) (ctx.swapLoan ℓ_new ℓ_old) A.absId extraIn
        (appliedTable ++ ((A.substLoan ℓ_new ℓ_old).allInSlotData (ctx.swapLoan ℓ_new ℓ_old).edgeChildTys).zip allIns) =
        extraInsEval ctx A.absId extraIn (appliedTable ++ (A.allInSlotData ctx.edgeChildTys).zip allIns) := by
      refine extraInsEval_congr_table ctx A.absId fun p _ => ?_
      dsimp only [extractChildVals]
      refine List.map_congr_left fun q hq => ?_
      rcases List.mem_mapIdx.mp hq with ⟨idx, _, rfl⟩
      refine lookupSlotDataVal_append_congr_right_lift appliedTable ?_
      refine findSome?_zip_forall₂_lift (hfor.imp ?_) hlen.symm
      intro x y hxy hmem
      rcases hmem with rfl | rfl
      · exact hxy.2 p.1 A.absId idx (.inl rfl)
      · exact hxy.2 p.1 A.absId idx (.inr rfl)
    have hch_s_eq : absChildOutShrInputs (GF := GF) (ctx.swapLoan ℓ_new ℓ_old) A.absId A.waitsOn =
        absChildOutShrInputs ctx A.absId A.waitsOn := by
      induction A.waitsOn with
      | nil => rfl
      | cons _ _ ih => dsimp only [absChildOutShrInputs]; rw [ih]; rfl
    have hprojs_sub : (A.substLoan ℓ_new ℓ_old).projs = A.projs.map (AbsProj.substLoan ℓ_new ℓ_old) := rfl
    irevert Hmut Hpmut Hpend Hch HchShr HexIn Hshr' Hpsi'
    rw [hmut, absMutLoanInputsNested_swap_lift σ (swapLoan_involutive_lift ℓ_new ℓ_old), hexIn_eq,
      hprojs_sub, absProjMutInputs_substLoan_lift,
      absPendingProjInputs_substLoan_lift _ _ _ _ _ _ hno_projs,
      absChildOutInputs_swapLoan_lift, hch_s_eq,
      shrTokBag_map_lift σ L S q_req ls_in',
      absProjShrInputs_substLoan_lift]
    iintro Hmut Hpmut Hpend Hch HchShr HexIn Hshr' Hpsi'
    imod Hfun $$ %allIns %nestedIns %Φ_panic %Ψ %(ls_in'.map σ) %⟨hlen, hnd, hcov⟩
        Hwp Hmut Hpmut Hpend Hch HchShr Hpm Hres HexIn HexShrIn Hshr' Hraw' Hpsh' Hpsi' with
      ⟨%allOuts, %ls_out, ⟨%hret, %hnd_o, %hcov_o⟩, HΨ, Hbm, Hpout, Hpend_out, HresLoan, Hrem, HremShr,
        Hshr_out, Hpso, Hextra, HextraShr⟩
    imodintro; iexists allOuts, (ls_out.map σ)
    isplitl []
    · ipureintro
      exact ⟨hret, List.Pairwise.map σ (fun _ _ h he => h (swapLoan_inj_lift ℓ_new ℓ_old he)) hnd_o,
        fun ℓ hs => List.mem_map.mpr ⟨σ ℓ, hcov_o (σ ℓ) hs, swapLoan_involutive_lift _ _ _⟩⟩
    have hch_o_eq : absChildOutOutputs (GF := GF) (ctx.swapLoan ℓ_new ℓ_old) A.absId
          (ctx.consumers A.absId) (allOuts.drop A.allOutSlotData.length) =
        absChildOutOutputs ctx A.absId (ctx.consumers A.absId) (allOuts.drop A.allOutSlotData.length) := by
      generalize allOuts.drop A.allOutSlotData.length = vs
      induction (ctx.consumers A.absId) generalizing vs with
      | nil => cases vs <;> rfl
      | cons _ _ ih =>
        dsimp only [absChildOutOutputs]
        have h1 : (ctx.swapLoan ℓ_new ℓ_old).edgeChildTys = ctx.edgeChildTys := rfl
        have h2 : (ctx.swapLoan ℓ_new ℓ_old).remAbs = ctx.remAbs := rfl
        rw [h1, h2]
        split
        · exact congrArg _ (ih _)
        · rfl
    have hexOut_eq : extraOutsEval (GF := GF) (ctx.swapLoan ℓ_new ℓ_old) A.absId extraOuts
          (allOuts.drop A.allOutSlotData.length) =
        extraOutsEval ctx A.absId extraOuts (allOuts.drop A.allOutSlotData.length) := by
      induction extraOuts with
      | nil => rfl
      | cons p ps ih =>
        dsimp only [extraOutsEval, List.foldr_cons, edgeSliceOf]
        have h1 : (ctx.swapLoan ℓ_new ℓ_old).edgeChildTys = ctx.edgeChildTys := rfl
        have h2 : (ctx.swapLoan ℓ_new ℓ_old).consumers = ctx.consumers := rfl
        rw [h1, h2]
    rw [hch_o_eq, hch_so_eq, hexOut_eq]
    iframe HΨ Hrem HremShr Hextra HextraShr
    isplitl [Hbm]
    · rw [hbor, absMutBorrowOutputsNested_swap_lift]; iexact Hbm
    isplitl [Hpout]
    · rw [absProjMutOutputs_substLoan_lift]; iexact Hpout
    isplitl [Hpend_out]
    · have hpend_in_eq : ∀ ℓ τ,
          lookupPendingLoanInVal ctx
            (appliedTable ++ ((A.substLoan ℓ_new ℓ_old).allInSlotData ctx.edgeChildTys).zip allIns) ℓ τ =
          lookupPendingLoanInVal ctx
            (appliedTable ++ (A.allInSlotData ctx.edgeChildTys).zip allIns) ℓ τ := fun ℓ τ => by
        dsimp only [lookupPendingLoanInVal]
        cases hk : ctx.loanChildSlot? ℓ with
        | none => rfl
        | some k =>
          obtain ⟨pid, cid, i, rfl⟩ := hloanChild ℓ k hk
          refine lookupSlotDataVal_append_congr_right_lift appliedTable ?_
          refine findSome?_zip_forall₂_lift (hfor.imp ?_) hlen.symm
          intro x y hxy hmem
          rcases hmem with rfl | rfl
          · exact hxy.2 pid cid i (.inl rfl)
          · exact hxy.2 pid cid i (.inr rfl)
      have hch_eq : (ctx.swapLoan ℓ_new ℓ_old).edgeChildTys = ctx.edgeChildTys := rfl
      rw [hch_eq, absPendingProjOutputs_substLoan_lift γt M ctx
          (appliedTable ++ ((A.substLoan ℓ_new ℓ_old).allInSlotData ctx.edgeChildTys).zip allIns)
          (appliedTable ++ (A.allInSlotData ctx.edgeChildTys).zip allIns)
          ℓ_new ℓ_old A.projs ((allOuts.take A.allOutSlotData.length).drop A.numOutSlots)
          hno_projs hpend_in_eq]
      iexact Hpend_out
    isplitl [HresLoan]
    · rw [absNestedLoanResiduals_swap_lift ctx ℓ_new ℓ_old]; iexact HresLoan
    isplitl [Hshr_out]
    · rw [shrTokBag_map_lift σ L S f_out (ls_out.map σ)]
      have hmap2 : (ls_out.map σ).map σ = ls_out := by
        rw [List.map_map]; simp [Function.comp_def, σ, swapLoan_involutive_lift]
      rw [hmap2]; iexact Hshr_out
    · rw [absProjShrOutputs_substLoan_lift]; iexact Hpso

theorem stateRel_substLoan_nested_sound {hlc : HasLC} {GF : BundledGFunctors}
    {Eff : LeanDev.ITree.Effect} [LLBC.Iris.LLBCGS hlc GF]
    [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] {γt : LLBC.ThreadId} {M : CoPset}
    {bMap : Var → Option PL.BlockId} {qTargets : FracMap}
    {L_ext : Loan → Option LLBC.Loan} {S_ext : ShrCtx} {ctx : NestedResCtx GF}
    {Ω_l : State} {ρ : SemEnv Eff} {ℓ_new ℓ_old : Loan}
    (hwf : NestedReorgBaseWF Ω_l ρ) (hfresh : Ω_l.FreshLoan ℓ_new) (hvalid : Ω_l.ValidSubstLoan ℓ_old)
    (hloanChild : ∀ ℓ k, ctx.loanChildSlot? ℓ = some k → ∃ pid cid i, k = .childOut pid cid i)
    {S_sym_ext : SymCtx} :
    OwnStateNestedBaseFrameAt (GF := GF) γt M bMap qTargets L_ext S_ext ctx Ω_l ρ S_sym_ext ⊢
      ⌜NestedReorgBaseWF (Ω_l.substLoan ℓ_new ℓ_old) ρ⌝ ∗
        OwnStateNestedBaseFrameAt γt M bMap qTargets L_ext S_ext (ctx.swapLoan ℓ_new ℓ_old)
          (Ω_l.substLoan ℓ_new ℓ_old) ρ S_sym_ext := by
  have hwf' := hwf.preserves_substLoan hfresh hvalid
  let σ := swapLoan_lift ℓ_new ℓ_old
  let Ω_r := Ω_l.substLoan ℓ_new ℓ_old
  have hsb_perm : (stateValSymBs Ω_r).Perm (stateValSymBs Ω_l) := by
    dsimp only [Ω_r, State.substLoan, stateValSymBs, stateEnvSymBs]
    have hperm_env : (Iris.Std.FiniteMap.toList (M := StateF)
        (Iris.Std.PartialMap.map (Val.substLoan ℓ_new ℓ_old) Ω_l.env)).Perm
        ((Iris.Std.FiniteMap.toList (M := StateF) Ω_l.env).map
          (fun kv => (kv.1, kv.2.substLoan ℓ_new ℓ_old))) :=
      Iris.Std.LawfulFiniteMap.toList_map (M := StateF) (f := Val.substLoan ℓ_new ℓ_old) (m := Ω_l.env)
    have hperm_esym : ((Iris.Std.FiniteMap.toList (M := StateF)
        (Iris.Std.PartialMap.map (Val.substLoan ℓ_new ℓ_old) Ω_l.env)).flatMap
          (fun p => valAllSymBs p.2)).Perm
        ((Iris.Std.FiniteMap.toList (M := StateF) Ω_l.env).flatMap (fun p => valAllSymBs p.2)) := by
      have hpf : ∀ {α β : Type} (f : α → List β) {xs ys : List α},
          xs.Perm ys → (xs.flatMap f).Perm (ys.flatMap f) := fun f xs ys hp => by
        induction hp with
        | nil => exact .rfl
        | cons _ _ ih => exact .append_left _ ih
        | swap x y l =>
          simp only [List.flatMap_cons, ← List.append_assoc]
          exact .append_right _ List.perm_append_comm
        | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
      refine (hpf (fun p => valAllSymBs p.2) hperm_env).trans ?_
      rw [List.flatMap_map]
      simp only [val_substLoan_allSymBs_lift]
      exact .refl _
    have heq_asym : (Ω_l.abs.map (RegionAbs.substLoan ℓ_new ℓ_old)).flatMap
        (fun A => A.vals.flatMap valAllSymBs) =
        Ω_l.abs.flatMap (fun A => A.vals.flatMap valAllSymBs) := by
      rw [List.flatMap_map]; congr 1; funext A
      simp only [RegionAbs.substLoan, List.flatMap_map, val_substLoan_allSymBs_lift]
    rw [heq_asym]
    exact hperm_esym.append_right _
  iintro Hst
  ieval (unfold OwnStateNestedBaseFrameAt) at Hst
  icases Hst with ⟨%L, %S, %S_sym, %uMap, %fracsEnv, %loanFracsEnv, %fracsReq, %fracsOut,
    %f_pool, %ls_pool, %hpin, Hst⟩
  ieval (unfold OwnStateNested) at Hst
  icases Hst with ⟨%edges, ⟨⟨%hnd, %hsb_nd, %hsb_some, %hproj_some, %hls, %hcov, %hpool_res,
    %hshr_e, %hshr_a, %hqt, %hS, %hval, %hagree, %hL_ext, %hS_ext, %hdag⟩, %hedges⟩,
    Henv, Habs, Hpool, Hsb⟩
  have hne_no : ℓ_new ≠ ℓ_old := fun he => hfresh (he ▸ State.containsLoan_of_validSubstLoan hvalid)
  have hqt_new_eq : qTargets ℓ_new = none := by
    cases h : qTargets ℓ_new with
    | none => rfl
    | some q => exact False.elim (not_containsBorrowShrRes_of_freshLoan_s4 hfresh (hqt ℓ_new q h).1)
  have hqt_old_eq : qTargets ℓ_old = none := by
    cases h : qTargets ℓ_old with
    | none => rfl
    | some q =>
      rcases hvalid with ⟨_, _, _, hnobr⟩ | ⟨hcs, _, _⟩
      · exact False.elim (hnobr (hqt ℓ_old q h).1)
      · exact False.elim ((hqt ℓ_old q h).2.1 hcs)
  have hqt_eq : ∀ ℓ, qTargets (σ ℓ) = qTargets ℓ := by
    intro ℓ; dsimp only [σ, swapLoan_lift]
    by_cases h1 : ℓ = ℓ_old
    · subst h1; simp [hqt_new_eq, hqt_old_eq]
    · by_cases h2 : ℓ = ℓ_new
      · subst h2; simp [hne_no, hqt_new_eq, hqt_old_eq]
      · simp [h1, h2]
  have hfold_eq : ∀ ℓ,
      FracMap.add (fun ℓ' => f_pool (σ ℓ'))
        (FracMap.add (foldEnvFrac Ω_r.env (fun id ℓ' => fracsEnv id (σ ℓ')))
          (foldAbsFrac Ω_r.abs (fun a ℓ' => fracsOut a (σ ℓ')))) ℓ =
      FracMap.add f_pool (FracMap.add (foldEnvFrac Ω_l.env fracsEnv)
        (foldAbsFrac Ω_l.abs fracsOut)) (σ ℓ) := fun ℓ => by
    dsimp only [Ω_r, State.substLoan]
    rw [foldEnvFrac_map_subst_lift (Val.substLoan ℓ_new ℓ_old) fracsEnv σ, foldAbsFrac_substLoan_lift]
    rfl
  have hfold_loan_eq : ∀ ℓ,
      foldEnvFrac Ω_r.env (fun id ℓ' => loanFracsEnv id (σ ℓ')) ℓ =
      foldEnvFrac Ω_l.env loanFracsEnv (σ ℓ) := fun ℓ => by
    dsimp only [Ω_r, State.substLoan]
    rw [foldEnvFrac_map_subst_lift (Val.substLoan ℓ_new ℓ_old) loanFracsEnv σ]
  have hclshr_r : ∀ ℓ, Ω_r.containsLoanShr ℓ ↔ Ω_l.containsLoanShr (σ ℓ) := fun ℓ => by
    refine ⟨fun h => ?_, fun h => ?_⟩
    · rcases h with ⟨id, w, hg, hcw⟩ | ⟨A, hA, hca⟩
      · rw [State.substLoan_apply, Option.map_eq_some_iff] at hg; rcases hg with ⟨z, hg₀, rfl⟩
        exact .inl ⟨id, z, hg₀, (val_substLoan_props_lift ℓ_new ℓ_old (val_containsLoan_false_of_fresh_lift hfresh hg₀)).2.2.2.1 ℓ ▸ hcw⟩
      · rcases List.mem_map.mp hA with ⟨A₀, hA₀, rfl⟩
        exact .inr ⟨A₀, hA₀, (regionAbs_substLoan_props_lift ℓ_new ℓ_old (fun v hv => absVal_containsLoan_false_of_fresh_lift hfresh hA₀ hv)).2.2.2 ℓ ▸ hca⟩
    · rcases h with ⟨id, z, hg₀, hcz⟩ | ⟨A₀, hA₀, hca⟩
      · exact .inl ⟨id, z.substLoan ℓ_new ℓ_old, by simp [Ω_r, State.substLoan_apply, hg₀],
          (val_substLoan_props_lift ℓ_new ℓ_old (val_containsLoan_false_of_fresh_lift hfresh hg₀)).2.2.2.1 ℓ |>.trans hcz⟩
      · exact .inr ⟨A₀.substLoan ℓ_new ℓ_old, List.mem_map_of_mem hA₀,
          (regionAbs_substLoan_props_lift ℓ_new ℓ_old (fun v hv => absVal_containsLoan_false_of_fresh_lift hfresh hA₀ hv)).2.2.2 ℓ |>.trans hca⟩
  have hcbor_r : ∀ ℓ, Ω_l.containsBorrowShrRes (σ ℓ) → Ω_r.containsBorrowShrRes ℓ := fun ℓ h => by
    rcases h with ⟨id, z, hg₀, hcz⟩ | ⟨A₀, hA₀, hca⟩
    · exact .inl ⟨id, z.substLoan ℓ_new ℓ_old, by simp [Ω_r, State.substLoan_apply, hg₀],
        (val_substLoan_props_lift ℓ_new ℓ_old (val_containsLoan_false_of_fresh_lift hfresh hg₀)).2.2.1 ℓ |>.trans hcz⟩
    · exact .inr ⟨A₀.substLoan ℓ_new ℓ_old, List.mem_map_of_mem hA₀,
        (regionAbs_substLoan_props_lift ℓ_new ℓ_old (fun v hv => absVal_containsLoan_false_of_fresh_lift hfresh hA₀ hv)).2.2.1 ℓ |>.trans hca⟩
  have hfind_no_new : ∀ ℓ₀ w₀, Ω_l.findSharedLoanVal? ℓ₀ = some w₀ → w₀.containsLoan ℓ_new = Bool.false :=
    fun _ _ hf => Bool.eq_false_iff.mpr fun hc => hfresh (containsLoan_of_findSharedLoanVal? hf (.inr hc))
  isplitl []; · ipureintro; exact hwf'
  unfold OwnStateNestedBaseFrameAt
  iexists (fun ℓ => L (σ ℓ)), (fun ℓ => S (σ ℓ)), S_sym, uMap,
    (fun id ℓ => fracsEnv id (σ ℓ)), (fun id ℓ => loanFracsEnv id (σ ℓ)),
    (fun a ℓ => fracsReq a (σ ℓ)), (fun a ℓ => fracsOut a (σ ℓ)),
    (fun ℓ => f_pool (σ ℓ)), (ls_pool.map σ)
  isplitl []
  · ipureintro
    intro σ' sr hs
    obtain ⟨⟨B, hB, τ, R, hp⟩, hnopl, hnv, hS⟩ := hpin σ' sr hs
    refine ⟨⟨B.substLoan ℓ_new ℓ_old, List.mem_map_of_mem hB, τ, R, ?_⟩, ?_, fun hc => ?_, hS⟩
    · exact List.mem_map.mpr ⟨.projBorrows σ' τ R, hp, rfl⟩
    · intro C hC p hpc hpl
      rcases List.mem_map.mp hC with ⟨C₀, hC₀, rfl⟩
      rcases List.mem_map.mp hpc with ⟨p₀, hp₀, rfl⟩
      have hpl₀ : p₀.isProjLoans = Bool.true := by cases p₀ <;> exact hpl
      have hsym₀ : (p₀.substLoan ℓ_new ℓ_old).symId = p₀.symId := by cases p₀ <;> rfl
      rw [hsym₀]; exact hnopl C₀ hC₀ p₀ hp₀ hpl₀
    · apply hnv
      rcases hc with ⟨id, w, hg, hcw⟩ | ⟨C, hC, hcw⟩
      · rw [State.substLoan_apply, Option.map_eq_some_iff] at hg
        rcases hg with ⟨z, hg₀, rfl⟩
        exact .inl ⟨id, z, hg₀, (val_containsSym_substLoan_lift ℓ_new ℓ_old z σ').symm.trans hcw⟩
      · rcases List.mem_map.mp hC with ⟨C₀, hC₀, rfl⟩
        simp only [RegionAbs.containsValsSym, RegionAbs.substLoan, List.any_eq_true, List.mem_map] at hcw
        rcases hcw with ⟨_, ⟨z, hz, rfl⟩, hcz⟩
        exact .inr ⟨C₀, hC₀, List.any_eq_true.mpr ⟨z, hz, (val_containsSym_substLoan_lift ℓ_new ℓ_old z σ').symm.trans hcz⟩⟩
  unfold OwnStateNested
  iexists edges
  isplitl []
  · ipureintro
    refine ⟨⟨by simpa [Ω_r, State.substLoan, List.map_map, Function.comp_def, RegionAbs.substLoan] using hnd,
      hsb_perm.nodup_iff.mpr hsb_nd,
      fun σ' hm => hsb_some σ' (hsb_perm.subset hm),
      fun B hB p hp hnp => by
        rcases List.mem_map.mp hB with ⟨A₀, hA₀, rfl⟩
        rcases List.mem_map.mp hp with ⟨p₀, hp₀, rfl⟩
        have hnp₀ : p₀.isPending = Bool.false := by
          cases p₀ with
          | projLoans _ _ _ | projBorrows _ _ _ => rfl
          | pendingProjLoans _ _ _ =>
            simp [AbsProj.substLoan] at hnp; split at hnp <;> simp [AbsProj.isPending, AbsProj.isPendingProjLoans] at hnp
          | pendingProjBorrows _ _ _ =>
            simp [AbsProj.substLoan] at hnp; split at hnp <;> simp [AbsProj.isPending, AbsProj.isPendingProjBorrows] at hnp
        have hsym_id : (p₀.substLoan ℓ_new ℓ_old).symId = p₀.symId := by cases p₀ <;> rfl
        have hty_eq : (p₀.substLoan ℓ_new ℓ_old).ty = p₀.ty := by cases p₀ <;> rfl
        rw [hsym_id, hty_eq]; exact hproj_some A₀ hA₀ p₀ hp₀ hnp₀,
      List.Pairwise.map σ (fun _ _ h he => h (swapLoan_inj_lift _ _ he)) hls,
      fun ℓ hs => List.mem_map.mpr ⟨σ ℓ, hcov (σ ℓ) hs, swapLoan_involutive_lift _ _ _⟩,
      fun ℓ hc => hpool_res (σ ℓ) ((hclshr_r ℓ).mp hc),
      ?_, ?_, ?_,
      fun ℓ hs => by rw [hfold_eq] at hs; exact hS (σ ℓ) hs,
      ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    · intro ℓ ⟨id, w, hg, hcw⟩; rw [hfold_eq, hfold_loan_eq]
      rw [State.substLoan_apply, Option.map_eq_some_iff] at hg; rcases hg with ⟨z, hg₀, rfl⟩
      rw [(val_substLoan_props_lift ℓ_new ℓ_old (val_containsLoan_false_of_fresh_lift hfresh hg₀)).2.2.2.1] at hcw
      exact hshr_e (σ ℓ) ⟨id, z, hg₀, hcw⟩
    · intro ℓ A hA hca; rw [hfold_eq]
      rcases List.mem_map.mp hA with ⟨A₀, hA₀, rfl⟩
      rw [(regionAbs_substLoan_props_lift ℓ_new ℓ_old (fun v hv => absVal_containsLoan_false_of_fresh_lift hfresh hA₀ hv)).2.2.2] at hca
      exact hshr_a (σ ℓ) A₀ hA₀ hca
    · intro ℓ q hq; rw [hfold_eq]
      obtain ⟨hbor, hnoc, hft⟩ := hqt (σ ℓ) q (by rw [hqt_eq]; exact hq)
      exact ⟨hcbor_r ℓ hbor, fun hc => hnoc ((hclshr_r ℓ).mp hc), hft⟩
    · intro ℓ v_shr' hf'
      rw [state_findSharedLoanVal?_substLoan_lift hfresh hwf.uniqueLoanShr hwf'.uniqueLoanShr,
        Option.map_eq_some_iff] at hf'
      rcases hf' with ⟨v_shr, hf, rfl⟩
      obtain ⟨u_pl, hv_s, hSℓ, hns_u, hm⟩ := hval (σ ℓ) v_shr hf
      exact ⟨u_pl, hv_s, hSℓ, hns_u, valMatchesLLBCShr_substLoan_lift (hfind_no_new (σ ℓ) v_shr hf) hm⟩
    · intro ℓ u_pl hv_s hq hs
      obtain ⟨w_s, hfw, hew⟩ := hagree (σ ℓ) u_pl hv_s (by rw [hqt_eq]; exact hq) hs
      refine ⟨w_s.substLoan ℓ_new ℓ_old, ?_,
        evalVal_substLoan_lift hfresh hwf.uniqueLoanShr hwf'.uniqueLoanShr (hfind_no_new (σ ℓ) w_s hfw) hew⟩
      rw [state_findSharedLoanVal?_substLoan_lift hfresh hwf.uniqueLoanShr hwf'.uniqueLoanShr, hfw]; rfl
    · intro ℓ ℓ_pl hLe
      obtain ⟨hcl, hnshr, hnmut, heqL⟩ := hL_ext ℓ ℓ_pl hLe
      have hne₁ : ℓ ≠ ℓ_new := fun he => hfresh (he ▸ hcl)
      have hne₂ : ℓ ≠ ℓ_old := fun he => by
        subst he
        rcases hvalid with ⟨hlm, _, _, _⟩ | ⟨hls', _, _⟩
        · exact hnmut hlm
        · exact hnshr hls'
      have hσ_id : σ ℓ = ℓ := by simp [σ, swapLoan_lift, hne₁, hne₂]
      refine ⟨?_, fun hc => hnshr (hσ_id ▸ (hclshr_r ℓ).mp hc), ?_, by dsimp only; rw [hσ_id, heqL]⟩
      · rcases hcl with ⟨id, z, hg₀, hcz⟩ | ⟨A₀, hA₀, hca⟩
        · exact .inl ⟨id, z.substLoan ℓ_new ℓ_old, by simp [State.substLoan_apply, hg₀],
            (val_substLoan_loan_ne_lift hne₁ hne₂ z).1.trans hcz⟩
        · refine .inr ⟨A₀.substLoan ℓ_new ℓ_old, List.mem_map_of_mem hA₀, ?_⟩
          simp only [RegionAbs.containsLoan, RegionAbs.containsValsLoan, RegionAbs.containsProjsLoan,
            RegionAbs.substLoan, Bool.or_eq_true, List.any_eq_true, List.mem_map] at hca ⊢
          rcases hca with ⟨z, hz, hcz⟩ | ⟨p, hp, hcp⟩
          · exact .inl ⟨z.substLoan ℓ_new ℓ_old, ⟨z, hz, rfl⟩, (val_substLoan_loan_ne_lift hne₁ hne₂ z).1.trans hcz⟩
          · refine .inr ⟨p.substLoan ℓ_new ℓ_old, ⟨p, hp, rfl⟩, ?_⟩
            cases p with
            | projLoans _ _ _ | projBorrows _ _ _ => cases hcp
            | pendingProjLoans ℓ' τ' R' | pendingProjBorrows ℓ' τ' R' =>
              dsimp only [AbsProj.substLoan, AbsProj.containsLoan] at hcp ⊢
              simp only [beq_iff_eq] at hcp; subst hcp
              simp [beq_false_of_ne hne₂]
      · rintro (⟨id, w, hg, hcw⟩ | ⟨A, hA, hca⟩)
        · rw [State.substLoan_apply, Option.map_eq_some_iff] at hg; rcases hg with ⟨z, hg₀, rfl⟩
          exact hnmut (.inl ⟨id, z, hg₀, (val_substLoan_loan_ne_lift hne₁ hne₂ z).2 ▸ hcw⟩)
        · rcases List.mem_map.mp hA with ⟨A₀, hA₀, rfl⟩
          simp only [RegionAbs.containsLoanMut, RegionAbs.substLoan, List.any_eq_true, List.mem_map] at hca
          rcases hca with ⟨_, ⟨z, hz, rfl⟩, hcz⟩
          exact hnmut (.inr ⟨A₀, hA₀, List.any_eq_true.mpr ⟨z, hz, (val_substLoan_loan_ne_lift hne₁ hne₂ z).2 ▸ hcz⟩⟩)
    · intro ℓ us hs
      obtain ⟨hq_some, hSℓ⟩ := hS_ext ℓ us hs
      have hne₁ : ℓ ≠ ℓ_new := fun he => by subst he; simp [hqt_new_eq] at hq_some
      have hne₂ : ℓ ≠ ℓ_old := fun he => by subst he; simp [hqt_old_eq] at hq_some
      exact ⟨hq_some, by simp [σ, swapLoan_lift, hne₁, hne₂, hSℓ]⟩
    · intro P hP
      dsimp only [Ω_r, State.substLoan] at hP ⊢
      rcases List.mem_map.mp hP with ⟨P₀, hP₀, rfl⟩
      have hP_id : (P₀.substLoan ℓ_new ℓ_old).absId = P₀.absId := rfl
      have hP_e : (P₀.substLoan ℓ_new ℓ_old).edgeOutTys = P₀.edgeOutTys := rfl
      have hP_c : (P₀.substLoan ℓ_new ℓ_old).consumers = P₀.consumers := rfl
      have hcons_sw : (ctx.swapLoan ℓ_new ℓ_old).consumers = ctx.consumers := rfl
      have hed_sw : (ctx.swapLoan ℓ_new ℓ_old).edgeChildTys = ctx.edgeChildTys := rfl
      obtain ⟨hc_nd, hc_iff, he_eq, hc_eq⟩ := hdag P₀ hP₀
      refine ⟨by rw [hP_id, hcons_sw]; exact hc_nd, ?_,
        by intro cid; rw [hP_id, hed_sw, RegionAbs.edgeOutTysFor, hP_e]; exact he_eq cid,
        by rw [hP_id, hcons_sw, hP_c]; exact hc_eq⟩
      intro cid
      rw [hP_id, hcons_sw, hc_iff]
      constructor
      · rintro ⟨C₀, hC₀, hCid, hCw⟩
        exact ⟨C₀.substLoan ℓ_new ℓ_old, List.mem_map_of_mem hC₀, hCid, hCw⟩
      · rintro ⟨C, hC, hCid, hCw⟩
        obtain ⟨C₀, hC₀, rfl⟩ := List.mem_map.mp hC
        exact ⟨C₀, hC₀, hCid, hCw⟩
    · intro e he
      obtain ⟨⟨P, hP, hPid⟩, ⟨C, hC, hCid, hwait⟩⟩ := hedges e he
      exact ⟨⟨P.substLoan ℓ_new ℓ_old, List.mem_map_of_mem hP, hPid⟩,
        ⟨C.substLoan ℓ_new ℓ_old, List.mem_map_of_mem hC, hCid, hwait⟩⟩
  · isplitl [Henv]
    · rw [show Ω_r.env = Iris.Std.PartialMap.map (Val.substLoan ℓ_new ℓ_old) Ω_l.env from rfl,
        BI.BigSepM.bigSepM_map]
      iapply (BI.BigSepM.bigSepM_mono (M := StateF) fun {id v} hget => ?_) $$ Henv
      have hno_v : v.containsLoan ℓ_new = Bool.false :=
        val_containsLoan_false_of_fresh_lift hfresh (show Ω_l id = some v from hget)
      obtain ⟨_, _, _, _, _, hnobm_eq, hisbot_eq⟩ := val_substLoan_props_lift ℓ_new ℓ_old hno_v
      iintro Hid
      icases (OwnIdEntry_equiv id v).mp $$ Hid with ⟨%v_llbc, %hv, %⟨hvar, hno_r, hbot⟩, Hpt, Hov⟩
      iapply (OwnIdEntry_equiv id (v.substLoan ℓ_new ℓ_old)).mpr
      iexists v_llbc, hv; isplitl []
      · ipureintro
        exact ⟨hvar, fun hn => hnobm_eq.trans (hno_r hn), fun hnb => hbot (by simpa [hisbot_eq] using hnb)⟩
      · iframe Hpt; iapply (ownValLoanFrac_substLoan_lift hno_v); iexact Hov
    · isplitl [Habs]
      · dsimp only [OwnAbsListNested, Ω_r, State.substLoan]; rw [BI.BigSepL.bigSepL_map]
        iapply (BI.BigSepL.bigSepL_mono (fun {_ A} hmem => ?_)) $$ Habs
        have hmemA : A ∈ Ω_l.abs := List.mem_of_getElem? hmem
        dsimp only [Function.comp_def, RegionAbs.substLoan]
        exact ownAbsEntryNested_substLoan_lift
          (Bool.eq_false_iff.mpr fun hc => hfresh (.inr ⟨A, hmemA, hc⟩)) hloanChild
      · isplitl [Hpool]
        · rw [shrTokBag_map_lift σ L S f_pool (ls_pool.map σ)]
          have hmap2 : (ls_pool.map σ).map σ = ls_pool := by
            rw [List.map_map]; simp [Function.comp_def, σ, swapLoan_involutive_lift]
          rw [hmap2]; iexact Hpool
        · iapply (symRawShrBagOf_perm hsb_perm).mpr; iexact Hsb

end NestedSubstLoan

/-! ## Section 2: `mergeAbs` Soundness (Lifted) -/

section NestedMergeAbs

variable {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
  {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem list_mem_abs_eq_of_nodup_s4_lift {abs : List RegionAbs}
    (hnd : (abs.map RegionAbs.absId).Nodup)
    {A B : RegionAbs} (hA : A ∈ abs) (hB : B ∈ abs) (hid : A.absId = B.absId) : A = B := by
  induction abs with
  | nil => cases hA
  | cons C rest ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnd
    rcases List.mem_cons.mp hA with rfl | hA' <;> rcases List.mem_cons.mp hB with rfl | hB'
    · rfl
    · exact absurd ⟨B, hB', hid.symm⟩ hnd.1
    · exact absurd ⟨A, hA', hid⟩ hnd.1
    · exact ih hnd.2 hA' hB'

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem regionAbs_containsLoan_iff_parts_lift (A : RegionAbs) (ℓ : Loan) :
    A.containsLoan ℓ = Bool.true ↔
      A.containsLoanShr ℓ = Bool.true ∨ A.containsBorrowShrRes ℓ = Bool.true ∨
      A.containsLoanMut ℓ = Bool.true ∨ A.containsBorrowMut ℓ = Bool.true ∨
      A.containsProjsLoan ℓ = Bool.true := by
  simp only [RegionAbs.containsLoan, RegionAbs.containsValsLoan, RegionAbs.containsLoanShr,
    RegionAbs.containsBorrowShrRes, RegionAbs.containsLoanMut, RegionAbs.containsBorrowMut,
    Bool.or_eq_true, List.any_eq_true]
  have hv : ∀ v : Val, v.containsLoan ℓ = Bool.true ↔
      v.containsLoanShr ℓ = Bool.true ∨ v.containsBorrowShrRes ℓ = Bool.true ∨
      v.containsLoanMut ℓ = Bool.true ∨ v.containsBorrowMut ℓ = Bool.true := by
    intro v; induction v <;> simp [Val.containsLoan, Val.containsLoanShr, Val.containsBorrowShrRes,
      Val.containsLoanMut, Val.containsBorrowMut] <;> grind
  constructor
  · rintro (⟨w, hw, hc⟩ | hk)
    · rcases (hv w).mp hc with h1 | h2 | h3 | h4
      · exact .inl ⟨w, hw, h1⟩
      · exact .inr (.inl ⟨w, hw, h2⟩)
      · exact .inr (.inr (.inl ⟨w, hw, h3⟩))
      · exact .inr (.inr (.inr (.inl ⟨w, hw, h4⟩)))
    · exact .inr (.inr (.inr (.inr hk)))
  · rintro (⟨w, hw, h⟩ | ⟨w, hw, h⟩ | ⟨w, hw, h⟩ | ⟨w, hw, h⟩ | hk)
    · exact .inl ⟨w, hw, (hv w).mpr (.inl h)⟩
    · exact .inl ⟨w, hw, (hv w).mpr (.inr (.inl h))⟩
    · exact .inl ⟨w, hw, (hv w).mpr (.inr (.inr (.inl h)))⟩
    · exact .inl ⟨w, hw, (hv w).mpr (.inr (.inr (.inr h)))⟩
    · exact .inr hk

private theorem interpAbs_of_interpAbsNested_noTail_lift
    {γt : LLBC.ThreadId} {M : CoPset} {L : Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx}
    {ctx : NestedResCtx GF} {A : RegionAbs} {v_back : BackClosure Eff}
    {q_req f_out : FracMap} {rawHeld : List (LLBC.Loan × ShrFrac × LLBC.Val)}
    {appliedTable : List ((SlotKey × DataTy) × DataVal)}
    {projShrHeld projMutHeld resHeld : IProp GF}
    {extraOuts extraIn : List (AbsId × (List DataVal → IProp GF))}
    {extraShrOuts extraShrIn : List (AbsId × IProp GF)}
    (hwaits : A.waitsOn = [])
    (hnop : ∀ p ∈ A.projs, p.isPending = Bool.false)
    (hnolm : ∀ p ∈ regionAbsLoanMutTys A, isNestedMutSlot p.2 = Bool.false)
    (hnobm : ∀ p ∈ regionAbsBorrowMutTys A, isNestedMutSlot p.2 = Bool.false)
    (hnoPure : A.noPureShr = Bool.false)
    (hchild : ctx.childTys A.absId = [])
    (hextraIn : extraIn = [])
    (hextraShrIn : extraShrIn = []) :
    InterpAbsNested (GF := GF) γt M L S S_sym ctx A v_back q_req rawHeld appliedTable
      projShrHeld projMutHeld resHeld f_out extraOuts extraIn extraShrOuts extraShrIn ⊢
    InterpAbs (GF := GF) γt M L S S_sym A v_back q_req rawHeld
      projShrHeld iprop(projMutHeld ∗ resHeld) f_out := by
  subst hextraIn; subst hextraShrIn
  have hpp_len : A.pendingProjLoansData.length = 0 := by
    dsimp only [RegionAbs.pendingProjLoansData]
    rw [List.length_eq_zero_iff, List.filterMap_eq_nil_iff]
    intro p hp
    have hfp := hnop p hp
    cases p <;> simp [AbsProj.isPending, AbsProj.isPendingProjLoans, AbsProj.isPendingProjBorrows] at hfp <;> rfl
  have hco_eq : A.childOutSlotData ctx.edgeChildTys = [] := by
    simp [RegionAbs.childOutSlotData, hwaits]
  have hallIn_eq : A.allInSlotData ctx.edgeChildTys = A.inSlotData := by
    simp only [RegionAbs.allInSlotData, hco_eq, List.append_nil,
      RegionAbs.pendingProjLoansData, RegionAbs.inSlotData]
    rw [List.filterMap_eq_nil_iff.mpr (fun p hp => by
      have hfp := hnop p hp
      cases p <;> simp [AbsProj.isPending, AbsProj.isPendingProjLoans, AbsProj.isPendingProjBorrows] at hfp <;> rfl),
      List.append_nil]
  have hallOut_eq : A.allOutSlotData = A.outSlotData := by
    simp only [RegionAbs.allOutSlotData, RegionAbs.pendingProjBorrowsData, RegionAbs.outSlotData]
    rw [List.filterMap_eq_nil_iff.mpr (fun p hp => by
      have hfp := hnop p hp
      cases p <;> simp [AbsProj.isPending, AbsProj.isPendingProjLoans, AbsProj.isPendingProjBorrows] at hfp <;> rfl),
      List.append_nil]
  have haps_in_emp : absPendingProjShrInputs (GF := GF) γt ctx A.projs = iprop(emp) := by
    suffices h : ∀ ps : List AbsProj, (∀ p ∈ ps, p.isPending = Bool.false) →
        absPendingProjShrInputs (GF := GF) γt ctx ps = iprop(emp) from h A.projs hnop
    intro ps hps; induction ps with
    | nil => rfl
    | cons p ps ih =>
      have hp := hps p List.mem_cons_self
      cases p with
      | pendingProjLoans _ _ _ => cases hp
      | pendingProjBorrows _ _ _ => cases hp
      | projLoans _ _ _ | projBorrows _ _ _ =>
        exact ih (fun q hq => hps q (List.mem_cons_of_mem _ hq))
  have haco_shr_emp : absChildOutShrInputs ctx A.absId A.waitsOn = iprop(emp) := by
    rw [hwaits]; rfl
  have hpp_in_emp : ∀ hvs, hvs = [] → absPendingProjInputs (GF := GF) γt ctx A.projs hvs = iprop(emp) := by
    intro hvs hnil; subst hnil
    suffices h : ∀ ps : List AbsProj, (∀ p ∈ ps, p.isPending = Bool.false) →
        absPendingProjInputs (GF := GF) γt ctx ps [] = iprop(emp) from h A.projs hnop
    intro ps hps; induction ps with
    | nil => rfl
    | cons p ps ih =>
      have hp := hps p List.mem_cons_self
      cases p with
      | pendingProjLoans _ _ _ => cases hp
      | pendingProjBorrows _ _ _ => cases hp
      | projLoans _ _ _ | projBorrows _ _ _ =>
        exact ih (fun q hq => hps q (List.mem_cons_of_mem _ hq))
  dsimp only [InterpAbsNested, InterpAbs]
  iintro ⟨%hfout, Hboth⟩
  isplitl []; · ipureintro; exact hfout
  isplit
  · iintro %Hp %ls_in %hpre Hbag Hraw Hpsh Hpsi
    icases BI.and_elim_l $$ Hboth with Hshr_fun
    ihave Hpp_in : absPendingProjShrInputs (GF := GF) γt ctx A.projs $$ []
    · rw [haps_in_emp]; ipureintro; trivial
    ihave Hco_in : absChildOutShrInputs ctx A.absId A.waitsOn $$ []
    · rw [haco_shr_emp]; ipureintro; trivial
    ihave HexShr_in : extraShrEval (GF := GF) [] $$ []
    · dsimp only [extraShrEval, List.foldr]; ipureintro; trivial
    imod Hshr_fun $$ %⟨Hp, hnoPure⟩ %ls_in %hpre Hbag Hraw Hpsh Hpsi Hpp_in Hco_in HexShr_in with
      ⟨%ls_out, %hpre_o, Hbag_o, Hpso, _⟩
    imodintro; iexists ls_out; isplitl []; · ipureintro; exact hpre_o
    iframe Hbag_o Hpso
  · icases BI.and_elim_r $$ Hboth with Hfun
    iintro %loanHVs %Φ_panic %Ψ %ls_in ⟨%hlen, %hnd, %hcov⟩ Hwp Hmut Hpmi ⟨Hpmut, Hres⟩ Hbag Hraw Hpsh Hpsi
    have hallIn_len : loanHVs.length = (A.allInSlotData ctx.edgeChildTys).length := by
      rw [hallIn_eq, ← RegionAbs.numInSlots]; exact hlen
    have hdrop_in_eq : (loanHVs.drop A.numInSlots).take A.pendingProjLoansData.length = [] := by
      rw [hpp_len, List.take_zero]
    have hdrop_ch_eq : loanHVs.drop (A.numInSlots + A.pendingProjLoansData.length) = [] := by
      rw [hpp_len, Nat.add_zero, List.drop_eq_nil_of_le (Nat.le_of_eq hlen)]
    have hdrop_proj_eq : (loanHVs.drop A.numLoansMut).take A.projLoansData.length = loanHVs.drop A.numLoansMut := by
      apply List.take_of_length_le
      rw [List.length_drop, hlen, RegionAbs.numInSlots_eq, Nat.add_sub_cancel_left]
      dsimp only [RegionAbs.projLoansData]; exact Nat.le_refl _
    ihave Hmut' : absMutLoanInputsNested (GF := GF) γt L (regionAbsLoanMutTys A)
        (loanHVs.take A.numLoansMut) [] $$ [Hmut]
    · rw [absMutLoanInputsNested_eq_stage1a hnolm]; iexact Hmut
    ihave Hpmi' : absProjMutInputs (GF := GF) γt S_sym A.projs
        ((loanHVs.drop A.numLoansMut).take A.projLoansData.length) $$ [Hpmi]
    · rw [hdrop_proj_eq]; iexact Hpmi
    ihave Hpp' : absPendingProjInputs (GF := GF) γt ctx A.projs
        ((loanHVs.drop A.numInSlots).take A.pendingProjLoansData.length) $$ []
    · rw [hpp_in_emp _ hdrop_in_eq]; ipureintro; trivial
    ihave Hch' : absChildOutInputs ctx A.absId A.waitsOn
        (loanHVs.drop (A.numInSlots + A.pendingProjLoansData.length)) $$ []
    · rw [hdrop_ch_eq, hwaits]; dsimp only [absChildOutInputs]; ipureintro; trivial
    ihave HchShr' : absChildOutShrInputs ctx A.absId A.waitsOn $$ []
    · rw [haco_shr_emp]; ipureintro; trivial
    ihave HexIn' : extraInsEval (GF := GF) ctx A.absId []
        (appliedTable ++ (A.allInSlotData ctx.edgeChildTys).zip loanHVs) $$ []
    · rw [extraInsEval_nil]; ipureintro; trivial
    ihave HexShrIn' : extraShrEval (GF := GF) [] $$ []
    · dsimp only [extraShrEval, List.foldr]; ipureintro; trivial
    let hnil_res : List (LLBC.Val × ShrList) := []
    imod Hfun $$ %loanHVs %hnil_res %Φ_panic %Ψ %ls_in %⟨hallIn_len, hnd, hcov⟩
        Hwp Hmut' Hpmi' Hpp' Hch' HchShr' Hpmut Hres HexIn' HexShrIn' Hbag Hraw Hpsh Hpsi with
      ⟨%allOuts, %ls_out, ⟨%hlen_out, %hnd_o, %hcov_o⟩, HΨ, Hout, Hpmo, _Hppo, _Hres_n, _Hrem, _HremShr, Hbag_o, Hpso, _HexOut, _HexShrOut⟩
    have hallOut_len : allOuts.length = A.numOutSlots := by
      rw [hallOut_eq, hchild, List.length_nil, Nat.add_zero] at hlen_out
      exact hlen_out
    have htake_allOut : allOuts.take A.allOutSlotData.length = allOuts := by
      apply List.take_of_length_le; rw [hallOut_eq, hallOut_len]; exact Nat.le_refl _
    have htake_numOut : allOuts.take A.numOutSlots = allOuts := by
      apply List.take_of_length_le; rw [hallOut_len]; exact Nat.le_refl _
    imodintro; iexists allOuts, ls_out
    isplitl []
    · ipureintro; exact ⟨hallOut_len, hnd_o, hcov_o⟩
    iframe HΨ Hbag_o Hpso
    rw [htake_allOut, htake_numOut, absMutBorrowOutputsNested_eq_stage1a hnobm]
    iframe Hout Hpmo

private theorem ownAbsEntry_of_ownAbsEntryNested_noTail_lift
    {γt : LLBC.ThreadId} {M : CoPset} {L : Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx} {ρ : SemEnv Eff}
    {ctx : NestedResCtx GF} {q_req f_out : FracMap} {A : RegionAbs}
    {extraOuts extraIn : List (AbsId × (List DataVal → IProp GF))}
    {extraShrOuts extraShrIn : List (AbsId × IProp GF)}
    (hwaits : A.waitsOn = [])
    (hnop : ∀ p ∈ A.projs, p.isPending = Bool.false)
    (hnolm : ∀ p ∈ regionAbsLoanMutTys A, isNestedMutSlot p.2 = Bool.false)
    (hnobm : ∀ p ∈ regionAbsBorrowMutTys A, isNestedMutSlot p.2 = Bool.false)
    (hnoPure : A.noPureShr = Bool.false)
    (hchild : ctx.childTys A.absId = [])
    (hextraShrIn : extraShrIn = [])
    (hnotStatic : A.isStatic = Bool.false) :
    OwnAbsEntryNested (GF := GF) γt M L S S_sym ρ ctx q_req f_out A extraOuts extraIn
        extraShrOuts extraShrIn ⊢
      OwnAbsEntry γt M L S S_sym ρ q_req f_out A := by
  dsimp only [OwnAbsEntryNested, OwnAbsEntry]
  rw [hnotStatic]; simp only [Bool.false_eq_true, ↓reduceIte]
  iintro ⟨#Hag, %v_back, %rawHeld, %appliedTable, %projShrHeld, %projMutHeld, %resHeld,
    ⟨%hb, %hq, _, %hexIn⟩, Hraw, Hpsh, Hpmut, Hres, Hinter⟩
  have hexIn_nil : extraIn = [] := List.eq_nil_iff_forall_not_mem.mpr fun p hp => by
    have hm := hexIn p hp; rw [hwaits] at hm; cases hm
  isplitl []; · iexact Hag
  iexists v_back, rawHeld, projShrHeld, iprop(projMutHeld ∗ resHeld)
  isplitl []; · ipureintro; exact ⟨hb, hq⟩
  iframe Hraw Hpsh
  isplitl [Hpmut Hres]; · iframe Hpmut Hres
  · iapply (interpAbs_of_interpAbsNested_noTail_lift hwaits hnop hnolm hnobm hnoPure hchild hexIn_nil hextraShrIn) $$ Hinter

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem MergeAbs.noPendingProjs_lift {A₀ A₁ A : RegionAbs} (hm : MergeAbs A₀ A₁ A)
    (hnp₀ : ∀ p ∈ A₀.projs, p.isPending = Bool.false)
    (hnp₁ : ∀ p ∈ A₁.projs, p.isPending = Bool.false) :
    ∀ p ∈ A.projs, p.isPending = Bool.false := by
  induction hm with
  | union =>
    intro p hp; rcases List.mem_append.mp hp with h | h
    · exact hnp₀ p h
    · exact hnp₁ p h
  | mutCancel _ _ _ ih => exact ih hnp₀ hnp₁
  | sharedCancel _ _ _ ih => exact ih hnp₀ hnp₁
  | projCancel hp₀ hp₁ _ _ _ ih =>
    refine ih (fun p hp => hnp₀ p ?_) (fun p hp => hnp₁ p ?_)
    · rw [hp₀]; rcases List.mem_append.mp hp with h | h
      · exact List.mem_append_left _ (List.mem_append_left _ h)
      · exact List.mem_append_right _ h
    · rw [hp₁]; rcases List.mem_append.mp hp with h | h
      · exact List.mem_append_left _ (List.mem_append_left _ h)
      · exact List.mem_append_right _ h

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem MergeAbs.vals_mem_lift {A₀ A₁ A : RegionAbs} (hm : MergeAbs A₀ A₁ A) :
    ∀ w ∈ A.vals, w ∈ A₀.vals ∨ w ∈ A₁.vals := by
  induction hm with
  | union => intro w hw; exact List.mem_append.mp hw
  | @mutCancel B₀ B₁ B _ _ p₀ s₀ p₁ s₁ hv₀ hv₁ _ ih =>
    intro w hw
    rcases ih w hw with h0 | h1
    · left; rw [hv₀]
      rcases List.mem_append.mp h0 with hp | hs
      · exact List.mem_append_left _ (List.mem_append_left _ hp)
      · exact List.mem_append_right _ hs
    · right; rw [hv₁]
      rcases List.mem_append.mp h1 with hp | hs
      · exact List.mem_append_left _ (List.mem_append_left _ hp)
      · exact List.mem_append_right _ hs
  | @sharedCancel B₀ B₁ B _ _ _ p₁ s₁ _ hv₁ _ ih =>
    intro w hw
    rcases ih w hw with h0 | h1
    · exact .inl h0
    · right; rw [hv₁]
      rcases List.mem_append.mp h1 with hp | hs
      · exact List.mem_append_left _ (List.mem_append_left _ hp)
      · exact List.mem_append_right _ hs
  | projCancel _ _ _ _ _ ih => exact ih

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem optQpLe_add_sub_self_lift (a b : Option ShrFrac) :
    optQpLe a (optQpAdd (optQpSub a b) b) := by
  apply optQpLe_of_srQv_le; intro p
  have h := srQv_sub_le a b p
  rw [srQv_add]
  grind

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private def toTypedSlot_lift (p : Loan × Ty) : Loan × DataTy := (p.1, eraseTyData p.2)

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private def slotListSep_lift
    (slotSep : (Loan × Ty) → DataVal → IProp GF) :
    List (Loan × Ty) → List DataVal → IProp GF
  | [], [] => iprop(emp)
  | p :: rest, hv :: hvs => iprop(slotSep p hv ∗ slotListSep_lift slotSep rest hvs)
  | _, _ => iprop(False)

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem slotListSep_append_cons_lift
    (slotSep : (Loan × Ty) → DataVal → IProp GF)
    (pre suf : List (Loan × Ty)) (p : Loan × Ty) (hvs₁ hvs₂ : List DataVal) (hv : DataVal)
    (hlen : hvs₁.length = pre.length) :
    slotListSep_lift slotSep (pre ++ p :: suf) (hvs₁ ++ hv :: hvs₂) ⊢
      slotSep p hv ∗ slotListSep_lift slotSep (pre ++ suf) (hvs₁ ++ hvs₂) := by
  induction pre generalizing hvs₁ with
  | nil => cases hvs₁ with | nil => exact .rfl | cons _ _ => cases hlen
  | cons q pre ih =>
    cases hvs₁ with
    | nil => cases hlen
    | cons w hvs₁ =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      dsimp only [List.cons_append, slotListSep_lift]
      iintro ⟨Hq, Hrest⟩
      icases (ih hvs₁ hlen) $$ Hrest with ⟨Hp, Hs⟩
      isplitl [Hp]; · iexact Hp
      · isplitl [Hq]; · iexact Hq
        · iexact Hs

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem lookupLoanDataVal_append_self_lift {pre suf : List (Loan × Ty)} {p : Loan × Ty}
    {hvs₁ hvs₂ : List DataVal} {hv : DataVal}
    (hlen : hvs₁.length = pre.length) (hnot : p.1 ∉ pre.map Prod.fst) :
    lookupLoanDataVal (((pre ++ p :: suf).map toTypedSlot_lift).zip (hvs₁ ++ hv :: hvs₂))
        (toTypedSlot_lift p) = hv := by
  induction pre generalizing hvs₁ with
  | nil =>
    cases hvs₁ with | nil => simp [lookupLoanDataVal, toTypedSlot_lift] | cons _ _ => cases hlen
  | cons q pre ih =>
    cases hvs₁ with | nil => cases hlen | cons w hvs₁ =>
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
    simp only [List.map_cons, List.mem_cons, not_or] at hnot
    have hne : toTypedSlot_lift q ≠ toTypedSlot_lift p := fun h =>
      hnot.1 (by simpa [toTypedSlot_lift] using (congrArg Prod.fst h).symm)
    simp only [List.cons_append, List.map_cons, List.zip_cons_cons, lookupLoanDataVal, List.findSome?_cons,
      beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte]
    exact ih hlen hnot.2

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem lookupLoanDataVal_append_ne_lift {pre suf : List (Loan × Ty)} {p q : Loan × Ty}
    {hvs₁ hvs₂ : List DataVal} {hv : DataVal}
    (hlen : hvs₁.length = pre.length) (hne : q.1 ≠ p.1) :
    lookupLoanDataVal (((pre ++ p :: suf).map toTypedSlot_lift).zip (hvs₁ ++ hv :: hvs₂))
        (toTypedSlot_lift q) =
      lookupLoanDataVal (((pre ++ suf).map toTypedSlot_lift).zip (hvs₁ ++ hvs₂))
        (toTypedSlot_lift q) := by
  induction pre generalizing hvs₁ with
  | nil =>
    cases hvs₁ with | nil => _ | cons _ _ => cases hlen
    have hne' : toTypedSlot_lift p ≠ toTypedSlot_lift q := fun h =>
      hne (by simpa [toTypedSlot_lift] using (congrArg Prod.fst h).symm)
    simp [lookupLoanDataVal, hne']
  | cons r pre ih =>
    cases hvs₁ with | nil => cases hlen | cons w hvs₁ =>
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
    by_cases hqr : toTypedSlot_lift r = toTypedSlot_lift q
    · simp only [List.cons_append, List.map_cons, List.zip_cons_cons, lookupLoanDataVal, List.findSome?_cons,
        beq_iff_eq, hqr, ↓reduceIte]
    · have ih' := ih hlen
      simp only [List.cons_append, List.map_cons, List.zip_cons_cons, lookupLoanDataVal, List.findSome?_cons,
        beq_false_of_ne hqr, Bool.false_eq_true, ↓reduceIte] at ih' ⊢
      exact ih'

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem slotListSep_perm_lift
    (slotSep : (Loan × Ty) → DataVal → IProp GF)
    {slots₁ slots₂ : List (Loan × Ty)} {hvs : List DataVal}
    (hperm : slots₁.Perm slots₂) (hnd : (slots₂.map Prod.fst).Nodup)
    (hlen : hvs.length = slots₂.length) :
    slotListSep_lift slotSep slots₂ hvs ⊢
      slotListSep_lift slotSep slots₁
        (slots₁.map (fun p => lookupLoanDataVal ((slots₂.map toTypedSlot_lift).zip hvs) (toTypedSlot_lift p))) := by
  have hsplit_mem : ∀ {α : Type} {x : α} {xs : List α}, x ∈ xs → ∃ pre suf, xs = pre ++ x :: suf := by
    intro α x xs hx; induction xs with
    | nil => cases hx
    | cons y ys ih =>
      rcases List.mem_cons.mp hx with rfl | hy
      · exact ⟨[], ys, rfl⟩
      · obtain ⟨pre, suf, rfl⟩ := ih hy; exact ⟨y :: pre, suf, rfl⟩
  have hsplit_idx : ∀ {α : Type} (k : Nat) (xs : List α), k < xs.length →
      ∃ (pre : List α) (x : α) (suf : List α), xs = pre ++ x :: suf ∧ pre.length = k := by
    intro α k; induction k with
    | zero => intro xs hk; cases xs with | nil => cases hk | cons x xs => exact ⟨[], x, xs, rfl, rfl⟩
    | succ k ih =>
      intro xs hk; cases xs with | nil => cases hk | cons y ys =>
      obtain ⟨pre, x, suf, rfl, hlen⟩ := ih ys (Nat.lt_of_succ_lt_succ hk)
      exact ⟨y :: pre, x, suf, rfl, congrArg Nat.succ hlen⟩
  induction slots₁ generalizing slots₂ hvs with
  | nil =>
    have hnil := hperm.nil_eq; subst hnil
    cases hvs with | nil => exact .rfl | cons _ _ => cases hlen
  | cons p rest ih =>
    obtain ⟨pre, suf, rfl⟩ := hsplit_mem (hperm.subset List.mem_cons_self)
    obtain ⟨hvs₁, hv, hvs₂, rfl, hlen₁⟩ := hsplit_idx pre.length hvs (by rw [hlen]; simp)
    simp only [List.map_append, List.map_cons, List.nodup_append, List.nodup_cons] at hnd
    have hnot_pre : p.1 ∉ pre.map Prod.fst := fun hm => hnd.2.2 p.1 hm p.1 List.mem_cons_self rfl
    have hperm_rest : rest.Perm (pre ++ suf) :=
      (hperm.trans List.perm_middle).cons_inv
    have hnd_rest : ((pre ++ suf).map Prod.fst).Nodup := by
      simp only [List.map_append, List.nodup_append]
      exact ⟨hnd.1, hnd.2.1.2, fun a ha b hb => hnd.2.2 a ha b (List.mem_cons_of_mem _ hb)⟩
    have hlen_rest : (hvs₁ ++ hvs₂).length = (pre ++ suf).length := by
      simp only [List.length_append, List.length_cons] at hlen ⊢; omega
    have hnd_1 : ((p :: rest).map Prod.fst).Nodup :=
      (hperm.map Prod.fst).nodup_iff.mpr (by
        simp only [List.map_append, List.map_cons, List.nodup_append, List.nodup_cons]
        exact hnd)
    simp only [List.map_cons, List.nodup_cons] at hnd_1
    have hmap_rest : rest.map (fun q => lookupLoanDataVal (((pre ++ p :: suf).map toTypedSlot_lift).zip (hvs₁ ++ hv :: hvs₂)) (toTypedSlot_lift q)) =
        rest.map (fun q => lookupLoanDataVal (((pre ++ suf).map toTypedSlot_lift).zip (hvs₁ ++ hvs₂)) (toTypedSlot_lift q)) := by
      refine List.map_congr_left fun q hq => ?_
      have hne : q.1 ≠ p.1 := fun he => hnd_1.1 (he ▸ List.mem_map_of_mem hq)
      exact lookupLoanDataVal_append_ne_lift hlen₁ hne
    rw [List.map_cons, lookupLoanDataVal_append_self_lift hlen₁ hnot_pre, hmap_rest]
    dsimp only [slotListSep_lift]
    refine (slotListSep_append_cons_lift slotSep pre suf p hvs₁ hvs₂ hv hlen₁).trans ?_
    exact BI.sep_mono .rfl (ih hperm_rest hnd_rest hlen_rest)

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem slotListSep_append_lift
    (slotSep : (Loan × Ty) → DataVal → IProp GF)
    {s₁ s₂ : List (Loan × Ty)} {h₁ h₂ : List DataVal} (hlen : h₁.length = s₁.length) :
    slotListSep_lift slotSep (s₁ ++ s₂) (h₁ ++ h₂) ⊣⊢
      slotListSep_lift slotSep s₁ h₁ ∗ slotListSep_lift slotSep s₂ h₂ := by
  induction s₁ generalizing h₁ with
  | nil => cases h₁ with | nil => exact BI.emp_sep.symm | cons _ _ => cases hlen
  | cons p s₁ ih =>
    cases h₁ with | nil => cases hlen | cons hv h₁ =>
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
    dsimp only [List.cons_append, slotListSep_lift]
    exact (BI.sep_congr_right (ih hlen)).trans BI.sep_assoc.symm

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem lookupLoanDataVal_append_of_not_mem_lift {t₁ t₂ : List ((Loan × DataTy) × DataVal)}
    {p : Loan × DataTy} (hnot : p.1 ∉ t₁.map (fun e => e.1.1)) :
    lookupLoanDataVal (t₁ ++ t₂) p = lookupLoanDataVal t₂ p := by
  induction t₁ with
  | nil => rfl
  | cons hd tl ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at hnot
    have hne : hd.1 ≠ p := fun h => hnot.1 (congrArg Prod.fst h).symm
    simp only [List.cons_append, lookupLoanDataVal, List.findSome?_cons, beq_false_of_ne hne,
      Bool.false_eq_true, ↓reduceIte]
    exact ih hnot.2

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem lookupLoanDataVal_append_of_mem_lift {t₁ t₂ : List ((Loan × DataTy) × DataVal)}
    {p : Loan × DataTy} (hmem : p ∈ t₁.map Prod.fst) :
    lookupLoanDataVal (t₁ ++ t₂) p = lookupLoanDataVal t₁ p := by
  induction t₁ with
  | nil => cases hmem
  | cons hd tl ih =>
    simp only [List.map_cons, List.mem_cons] at hmem
    rcases hmem with rfl | hmem
    · simp [lookupLoanDataVal]
    · by_cases heq : hd.1 = p
      · simp [lookupLoanDataVal, heq]
      · simp only [List.cons_append, lookupLoanDataVal, List.findSome?_cons, beq_false_of_ne heq,
          Bool.false_eq_true, ↓reduceIte]; exact ih hmem

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem absMutLoanInputs_eq_slotListSep_lift
    (γt : LLBC.ThreadId) (L : Loan → LLBC.Loan) (slots : List (Loan × Ty)) (hvs : List DataVal) :
    absMutLoanInputs (GF := GF) γt L slots hvs =
      slotListSep_lift (fun p hv => iprop(∃ (v_in_llbc : LLBC.Val),
        ((L p.1) ↦mut[γt] v_in_llbc) ∗ ⌜OwnPlainValTy p.2 v_in_llbc hv⌝)) slots hvs := by
  induction slots generalizing hvs with
  | nil => cases hvs <;> rfl
  | cons p ps ih =>
    rcases p with ⟨ℓ, τ⟩; cases hvs with
    | nil => rfl
    | cons _ _ => dsimp only [absMutLoanInputs, slotListSep_lift]; rw [ih]

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem absMutBorrowOutputs_eq_slotListSep_lift
    (γt : LLBC.ThreadId) (L : Loan → LLBC.Loan)
    (slots : List (Loan × Ty)) (hvs : List DataVal) :
    absMutBorrowOutputs (GF := GF) γt L slots hvs =
      slotListSep_lift (fun p hv =>
        iprop(∃ (v_out_llbc : LLBC.Val),
          ((L p.1) ↦mut[γt] v_out_llbc) ∗ ⌜OwnPlainValTy p.2 v_out_llbc hv⌝)) slots hvs := by
  induction slots generalizing hvs with
  | nil => cases hvs <;> rfl
  | cons p ps ih =>
    rcases p with ⟨ℓ, τ⟩; cases hvs with
    | nil => rfl
    | cons _ _ =>
      dsimp only [absMutBorrowOutputs, slotListSep_lift]; rw [ih]

private theorem MergeAbs.slot_decomp_lift {A₀ A₁ A : RegionAbs} (hm : MergeAbs A₀ A₁ A) :
    ∃ canc lm₀_rem bm₁_rem : List (Loan × Ty),
      (regionAbsLoanMutTys A₀).Perm (canc ++ lm₀_rem) ∧
      (regionAbsLoanMutTys A).Perm (lm₀_rem ++ regionAbsLoanMutTys A₁) ∧
      (regionAbsBorrowMutTys A₁).Perm (canc ++ bm₁_rem) ∧
      (regionAbsBorrowMutTys A).Perm (regionAbsBorrowMutTys A₀ ++ bm₁_rem) ∧
      (∀ ℓ, A.containsBorrowShrRes ℓ = Bool.true →
        (A₀.containsBorrowShrRes ℓ || A₁.containsBorrowShrRes ℓ) = Bool.true) ∧
      (∀ ℓ, A₀.containsBorrowShrRes ℓ = Bool.true → A.containsBorrowShrRes ℓ = Bool.true) ∧
      (∀ ℓ, A₁.containsBorrowShrRes ℓ = Bool.true → A.containsBorrowShrRes ℓ = Bool.false →
        A₀.containsLoanShr ℓ = Bool.true) ∧
      (∀ ℓ, (A₀.containsLoanShr ℓ || A₁.containsLoanShr ℓ) = Bool.true → A.containsLoanShr ℓ = Bool.true) := by
  induction hm with
  | union A₀ A₁ absId =>
    refine ⟨[], regionAbsLoanMutTys A₀, regionAbsBorrowMutTys A₁, .rfl, ?_, .rfl, ?_, ?_, ?_, ?_, ?_⟩
    · simp [regionAbsLoanMutTys]
    · simp [regionAbsBorrowMutTys]
    · intro ℓ h; simpa [RegionAbs.containsBorrowShrRes, List.any_append] using h
    · intro ℓ h; simp [RegionAbs.containsBorrowShrRes, List.any_append] at h ⊢; exact .inl h
    · intro ℓ h₁ h; simp [RegionAbs.containsBorrowShrRes, List.any_append] at h₁ h
      obtain ⟨x, hx, hcx⟩ := h₁; exact absurd hcx (by simp [h.2 x hx])
    · intro ℓ h; simpa [RegionAbs.containsLoanShr, List.any_append] using h
  | mutCancel hvals₀ hvals₁ hmerge ih =>
    rename_i A₀ A₁ A ℓ τ pre₀ suf₀ pre₁ suf₁
    obtain ⟨canc, lm₀_rem, bm₁_rem, hp_lm0, hp_lmA, hp_bm1, hp_bmA, hc₁, hc₂, hc₃, hc₄⟩ := ih
    have hlm0 : (regionAbsLoanMutTys A₀).Perm ((ℓ, τ) :: regionAbsLoanMutTys { A₀ with vals := pre₀ ++ suf₀ }) := by
      simp only [regionAbsLoanMutTys, hvals₀, List.flatMap_append, List.flatMap_cons,
        activeLoanMutTys, List.append_assoc, List.singleton_append]
      exact List.perm_middle
    have hbm1 : (regionAbsBorrowMutTys A₁).Perm ((ℓ, τ) :: regionAbsBorrowMutTys { A₁ with vals := pre₁ ++ suf₁ }) := by
      simp only [regionAbsBorrowMutTys, hvals₁, List.flatMap_append, List.flatMap_cons,
        activeBorrowMutTys, Val.ty, List.append_assoc, List.singleton_append]
      exact List.perm_middle
    have hlm1 : regionAbsLoanMutTys { A₁ with vals := pre₁ ++ suf₁ } = regionAbsLoanMutTys A₁ := by
      simp [regionAbsLoanMutTys, hvals₁, activeLoanMutTys]
    have hbm0 : regionAbsBorrowMutTys { A₀ with vals := pre₀ ++ suf₀ } = regionAbsBorrowMutTys A₀ := by
      simp [regionAbsBorrowMutTys, hvals₀, activeBorrowMutTys]
    have hb0 : ∀ ℓ', ({ A₀ with vals := pre₀ ++ suf₀ } : RegionAbs).containsBorrowShrRes ℓ' =
        A₀.containsBorrowShrRes ℓ' := fun ℓ' => by
      simp [RegionAbs.containsBorrowShrRes, hvals₀, List.any_append, Val.containsBorrowShrRes]
    have hb1 : ∀ ℓ', ({ A₁ with vals := pre₁ ++ suf₁ } : RegionAbs).containsBorrowShrRes ℓ' =
        A₁.containsBorrowShrRes ℓ' := fun ℓ' => by
      simp [RegionAbs.containsBorrowShrRes, hvals₁, List.any_append, Val.containsBorrowShrRes]
    have hs0 : ∀ ℓ', ({ A₀ with vals := pre₀ ++ suf₀ } : RegionAbs).containsLoanShr ℓ' =
        A₀.containsLoanShr ℓ' := fun ℓ' => by
      simp [RegionAbs.containsLoanShr, hvals₀, List.any_append, Val.containsLoanShr]
    have hs1 : ∀ ℓ', ({ A₁ with vals := pre₁ ++ suf₁ } : RegionAbs).containsLoanShr ℓ' =
        A₁.containsLoanShr ℓ' := fun ℓ' => by
      simp [RegionAbs.containsLoanShr, hvals₁, List.any_append, Val.containsLoanShr]
    refine ⟨(ℓ, τ) :: canc, lm₀_rem, bm₁_rem,
      hlm0.trans (.cons _ hp_lm0), hlm1 ▸ hp_lmA,
      hbm1.trans (.cons _ hp_bm1), hbm0 ▸ hp_bmA, fun ℓ' h => ?_, fun ℓ' h => ?_, fun ℓ' h h' => ?_,
      fun ℓ' h => ?_⟩
    · have := hc₁ ℓ' h; rwa [hb0, hb1] at this
    · exact hc₂ ℓ' (by rw [hb0]; exact h)
    · rw [← hs0]; exact hc₃ ℓ' (by rw [hb1]; exact h) h'
    · exact hc₄ ℓ' (by rw [hs0, hs1]; exact h)
  | @sharedCancel A₀ A₁ A ℓ τ v pre₁ suf₁ hloan hvals₁ hmerge ih =>
    obtain ⟨canc, lm₀_rem, bm₁_rem, hp_lm0, hp_lmA, hp_bm1, hp_bmA, hc₁, hc₂, hc₃, hc₄⟩ := ih
    have hlm1 : regionAbsLoanMutTys { A₁ with vals := pre₁ ++ suf₁ } = regionAbsLoanMutTys A₁ := by
      simp [regionAbsLoanMutTys, hvals₁, activeLoanMutTys]
    have hbm1 : regionAbsBorrowMutTys { A₁ with vals := pre₁ ++ suf₁ } = regionAbsBorrowMutTys A₁ := by
      simp [regionAbsBorrowMutTys, hvals₁, activeBorrowMutTys]
    have hb1 : ∀ ℓ', A₁.containsBorrowShrRes ℓ' = ((ℓ' == ℓ) ||
        ({ A₁ with vals := pre₁ ++ suf₁ } : RegionAbs).containsBorrowShrRes ℓ') := fun ℓ' => by
      simp only [RegionAbs.containsBorrowShrRes, hvals₁, List.any_append, List.any_cons, List.any_nil,
        Val.containsBorrowShrRes, Bool.or_false]
      cases (pre₁.any fun v => v.containsBorrowShrRes ℓ') <;> cases (ℓ' == ℓ) <;> simp
    have hs1 : ∀ ℓ', ({ A₁ with vals := pre₁ ++ suf₁ } : RegionAbs).containsLoanShr ℓ' = A₁.containsLoanShr ℓ' :=
      fun ℓ' => by simp [RegionAbs.containsLoanShr, hvals₁, List.any_append, Val.containsLoanShr]
    have hA₀ℓ : A₀.containsLoanShr ℓ = Bool.true :=
      List.any_eq_true.mpr ⟨_, hloan, by simp [Val.containsLoanShr]⟩
    refine ⟨canc, lm₀_rem, bm₁_rem, hp_lm0, hlm1 ▸ hp_lmA, hbm1 ▸ hp_bm1, hp_bmA,
      fun ℓ' h => ?_, hc₂, fun ℓ' h h' => ?_, fun ℓ' h => ?_⟩
    · have := hc₁ ℓ' h; rw [hb1]; cases h0 : A₀.containsBorrowShrRes ℓ' <;> simp_all
    · rw [hb1] at h
      by_cases he : ℓ' = ℓ
      · subst he; exact hA₀ℓ
      · simp [he] at h; exact hc₃ ℓ' h h'
    · exact hc₄ ℓ' (by rw [hs1]; exact h)
  | projCancel _ _ _ _ _ ih => exact ih

private theorem MergeAbs.topBorrowShrRes_decomp_lift {A₀ A₁ A : RegionAbs}
    (hm : MergeAbs A₀ A₁ A) :
    (∀ ℓ, A.containsTopBorrowShrRes ℓ = Bool.true →
      (A₀.containsTopBorrowShrRes ℓ || A₁.containsTopBorrowShrRes ℓ) = Bool.true) ∧
    (∀ ℓ, A₀.containsTopBorrowShrRes ℓ = Bool.true → A.containsTopBorrowShrRes ℓ = Bool.true) ∧
    (∀ ℓ, A₁.containsTopBorrowShrRes ℓ = Bool.true → A.containsTopBorrowShrRes ℓ = Bool.false →
      A₀.containsLoanShr ℓ = Bool.true) := by
  induction hm with
  | union A₀ A₁ absId =>
    refine ⟨?_, ?_, ?_⟩
    · intro ℓ h; simpa [RegionAbs.containsTopBorrowShrRes, List.any_append] using h
    · intro ℓ h; simp [RegionAbs.containsTopBorrowShrRes, List.any_append] at h ⊢; exact .inl h
    · intro ℓ h₁ h; simp only [RegionAbs.containsTopBorrowShrRes, List.any_append, Bool.or_eq_false_iff] at h₁ h
      rw [h₁] at h; cases h.2
  | @mutCancel A₀ A₁ A ℓ τ pre₀ suf₀ pre₁ suf₁ hvals₀ hvals₁ hmerge ih =>
    obtain ⟨hc₁, hc₂, hc₃⟩ := ih
    have hb0 : ∀ ℓ', ({ A₀ with vals := pre₀ ++ suf₀ } : RegionAbs).containsTopBorrowShrRes ℓ' =
        A₀.containsTopBorrowShrRes ℓ' := fun ℓ' => by
      simp [RegionAbs.containsTopBorrowShrRes, hvals₀, List.any_append, Val.containsTopBorrowShrRes]
    have hb1 : ∀ ℓ', ({ A₁ with vals := pre₁ ++ suf₁ } : RegionAbs).containsTopBorrowShrRes ℓ' =
        A₁.containsTopBorrowShrRes ℓ' := fun ℓ' => by
      simp [RegionAbs.containsTopBorrowShrRes, hvals₁, List.any_append, Val.containsTopBorrowShrRes]
    have hs0 : ∀ ℓ', ({ A₀ with vals := pre₀ ++ suf₀ } : RegionAbs).containsLoanShr ℓ' =
        A₀.containsLoanShr ℓ' := fun ℓ' => by
      simp [RegionAbs.containsLoanShr, hvals₀, List.any_append, Val.containsLoanShr]
    refine ⟨fun ℓ' h => ?_, fun ℓ' h => ?_, fun ℓ' h h' => ?_⟩
    · have := hc₁ ℓ' h; rwa [hb0, hb1] at this
    · exact hc₂ ℓ' (by rw [hb0]; exact h)
    · rw [← hs0]; exact hc₃ ℓ' (by rw [hb1]; exact h) h'
  | @sharedCancel A₀ A₁ A ℓ τ v pre₁ suf₁ hloan hvals₁ hmerge ih =>
    obtain ⟨hc₁, hc₂, hc₃⟩ := ih
    have hb1 : ∀ ℓ', A₁.containsTopBorrowShrRes ℓ' = ((ℓ == ℓ') ||
        ({ A₁ with vals := pre₁ ++ suf₁ } : RegionAbs).containsTopBorrowShrRes ℓ') := fun ℓ' => by
      simp only [RegionAbs.containsTopBorrowShrRes, hvals₁, List.any_append, List.any_cons, List.any_nil,
        Val.containsTopBorrowShrRes, Bool.or_false]
      cases (pre₁.any fun v => v.containsTopBorrowShrRes ℓ') <;> cases (ℓ == ℓ') <;> simp
    have hA₀ℓ : A₀.containsLoanShr ℓ = Bool.true :=
      List.any_eq_true.mpr ⟨_, hloan, by simp [Val.containsLoanShr]⟩
    refine ⟨fun ℓ' h => ?_, hc₂, fun ℓ' h h' => ?_⟩
    · have := hc₁ ℓ' h; rw [hb1]; cases h0 : A₀.containsTopBorrowShrRes ℓ' <;> simp_all
    · rw [hb1] at h
      by_cases he : ℓ = ℓ'
      · subst he; exact hA₀ℓ
      · simp [he] at h; exact hc₃ ℓ' h h'
  | projCancel _ _ _ _ _ ih => exact ih

private theorem mrg_le_listSumCnt_of_mem_lift {cnt : Val → Nat} :
    ∀ {xs : List Val} {z : Val}, z ∈ xs → cnt z ≤ listSumCnt cnt xs
  | [], _, h => nomatch h
  | x :: xs, z, h => by
    have ih : z ∈ xs → cnt z ≤ listSumCnt cnt xs := fun h' => mrg_le_listSumCnt_of_mem_lift h'
    simp only [listSumCnt, List.map_cons, List.sum_cons] at ih ⊢
    rcases List.mem_cons.mp h with rfl | h'
    · omega
    · have := ih h'; omega

private theorem mrg_le_absSumCnt_of_mem_lift {cnt : Val → Nat} :
    ∀ {As : List RegionAbs} {B : RegionAbs}, B ∈ As → listSumCnt cnt B.vals ≤ absSumCnt cnt As
  | [], _, h => nomatch h
  | A :: As, B, hB => by
    rw [absSumCnt_cons]
    rcases List.mem_cons.mp hB with rfl | h'
    · omega
    · have := mrg_le_absSumCnt_of_mem_lift (cnt := cnt) h'; omega

private theorem mrg_two_le_absSumCnt_lift {cnt : Val → Nat} :
    ∀ {As : List RegionAbs} {B₁ B₂ : RegionAbs}, B₁ ∈ As → B₂ ∈ As → B₁.absId ≠ B₂.absId →
      listSumCnt cnt B₁.vals + listSumCnt cnt B₂.vals ≤ absSumCnt cnt As
  | [], _, _, h, _, _ => nomatch h
  | A :: As, B₁, B₂, h₁, h₂, hne => by
    rw [absSumCnt_cons]
    rcases List.mem_cons.mp h₁ with rfl | h₁'
    · rcases List.mem_cons.mp h₂ with rfl | h₂'
      · exact absurd rfl hne
      · have := mrg_le_absSumCnt_of_mem_lift (cnt := cnt) h₂'; omega
    · rcases List.mem_cons.mp h₂ with rfl | h₂'
      · have := mrg_le_absSumCnt_of_mem_lift (cnt := cnt) h₁'; omega
      · have := mrg_two_le_absSumCnt_lift (cnt := cnt) h₁' h₂' hne; omega

private theorem mrg_listSumCnt_pos_lift {B : RegionAbs} {ℓ : Loan} (h : B.containsLoanShr ℓ = Bool.true) :
    1 ≤ listSumCnt (Val.countLoanShr ℓ) B.vals := by
  obtain ⟨z, hz, hcz⟩ := List.any_eq_true.mp h
  exact Nat.le_trans (Val.containsLoanShr_iff_countLoanShr_pos.mp hcz) (mrg_le_listSumCnt_of_mem_lift hz)

private theorem mrg_abs_loanShr_unique_lift {Ω : State} (hu : Ω.UniqueLoanShr) {B₁ B₂ : RegionAbs}
    (h₁ : B₁ ∈ Ω.abs) (h₂ : B₂ ∈ Ω.abs) (hne : B₁.absId ≠ B₂.absId) {ℓ : Loan}
    (hc : B₁.containsLoanShr ℓ = Bool.true) : B₂.containsLoanShr ℓ = Bool.false := by
  cases hc₂ : B₂.containsLoanShr ℓ
  · rfl
  · have := mrg_two_le_absSumCnt_lift (cnt := Val.countLoanShr ℓ) h₁ h₂ hne
    have := mrg_listSumCnt_pos_lift hc; have := mrg_listSumCnt_pos_lift hc₂
    have := (hu ℓ).2.2.1; omega

private theorem mrg_abs_loanShr_not_env_lift {Ω : State} (hu : Ω.UniqueLoanShr) {B : RegionAbs}
    (hB : B ∈ Ω.abs) {ℓ : Loan} (hc : B.containsLoanShr ℓ = Bool.true) :
    ¬ ∃ id v, Ω id = some v ∧ v.containsLoanShr ℓ = Bool.true := by
  rintro ⟨id, v, hg, hcv⟩
  exact (hu ℓ).2.2.2 ⟨⟨id, v, hg, Val.containsLoanShr_iff_countLoanShr_pos.mp hcv⟩,
    Nat.le_trans (mrg_listSumCnt_pos_lift hc) (mrg_le_absSumCnt_of_mem_lift hB)⟩

private theorem mrg_optQp_rearrange_lift (a b c k : Option ShrFrac) :
    optQpAdd a (optQpAdd b (optQpAdd c k)) = optQpAdd (optQpAdd a (optQpAdd b k)) c := by
  apply srQv_inj; intro p; simp only [srQv_add]; grind

private theorem mrg_optQp_assoc3_lift (p e r c : Option ShrFrac) :
    optQpAdd p (optQpAdd e (optQpAdd r c)) = optQpAdd (optQpAdd p (optQpAdd e r)) c := by
  apply srQv_inj; intro q; simp only [srQv_add]; grind

private theorem list_le_sum_lift {x : Nat} {xs : List Nat} (hx : x ∈ xs) : x ≤ xs.sum := by
  induction xs with
  | nil => cases hx
  | cons y ys ih =>
    rcases List.mem_cons.mp hx with rfl | hy
    · simp
    · have := ih hy; simp; omega

private theorem sum_two_le_map_lift {α : Type} [DecidableEq α] (f : α → Nat) {xs : List α} {a b : α}
    (hnd : xs.Nodup) (ha : a ∈ xs) (hb : b ∈ xs) (hne : a ≠ b) :
    f a + f b ≤ (xs.map f).sum := by
  induction xs with
  | nil => cases ha
  | cons x xs ih =>
    simp only [List.nodup_cons, List.mem_cons, List.map_cons, List.sum_cons] at hnd ha hb ⊢
    rcases ha with rfl | ha <;> rcases hb with rfl | hb
    · exact absurd rfl hne
    · have := list_le_sum_lift (List.mem_map_of_mem (f := f) hb); omega
    · have := list_le_sum_lift (List.mem_map_of_mem (f := f) ha); omega
    · have := ih hnd.2 ha hb; omega

private theorem nodup_of_count_le_one_lift {α : Type} [DecidableEq α] {xs : List α}
    (hc : ∀ x, xs.count x ≤ 1) : xs.Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons a xs ih =>
    rw [List.nodup_cons]; refine ⟨fun hm => ?_, ih fun x => ?_⟩
    · have h1 : xs.count a ≥ 1 := List.count_pos_iff.mpr hm
      have h2 := hc a; simp at h2; omega
    · have h2 := hc x; simp only [List.count_cons] at h2; split at h2 <;> omega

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

private theorem disj_loansMut_of_mem_lift {Ω : State} (hwf : PartialStateWF Ω) {A₀ A₁ : RegionAbs}
    (hA₀ : A₀ ∈ Ω.abs) (hA₁ : A₁ ∈ Ω.abs) (hne : A₀.absId ≠ A₁.absId) :
    ∀ p ∈ regionAbsLoanMutTys A₀, ∀ q ∈ regionAbsLoanMutTys A₁, p.1 ≠ q.1 := by
  rintro ⟨ℓ, τ₀⟩ hp ⟨ℓ', τ₁⟩ hq heq; simp only at heq; subst heq
  have hcv : ∀ v : Val, ((activeLoanMutTys v).map Prod.fst).count ℓ = v.countLoanMut ℓ := fun v => by
    induction v <;> simp_all [activeLoanMutTys, Val.countLoanMut, List.count_append]
    · split <;> simp_all [eq_comm]
  have hvs : ∀ vs : List Val, ((vs.flatMap activeLoanMutTys).map Prod.fst).count ℓ =
      (vs.map (fun v => v.countLoanMut ℓ)).sum := fun vs => by
    induction vs with | nil => simp | cons v vs ih => simp [List.map_append, List.count_append, hcv, ih]
  have hc0 : 1 ≤ A₀.countLoanMut ℓ := by
    have hpos := List.count_pos_iff.mpr (List.mem_map_of_mem (f := Prod.fst) hp)
    rw [show regionAbsLoanMutTys A₀ = A₀.vals.flatMap activeLoanMutTys from rfl, hvs] at hpos; exact hpos
  have hc1 : 1 ≤ A₁.countLoanMut ℓ := by
    have hpos := List.count_pos_iff.mpr (List.mem_map_of_mem (f := Prod.fst) hq)
    rw [show regionAbsLoanMutTys A₁ = A₁.vals.flatMap activeLoanMutTys from rfl, hvs] at hpos; exact hpos
  have hsum := sum_two_le_map_lift (fun B => B.countLoanMut ℓ)
    (List.Pairwise.of_map RegionAbs.absId (fun {_ _} h he => h (congrArg RegionAbs.absId he)) hwf.allUniqueAbs)
    hA₀ hA₁ (fun h => hne (congrArg RegionAbs.absId h))
  have hle := (hwf.uniqueLoanMut ℓ).2.2.1
  change (Ω.abs.map fun B => B.countLoanMut ℓ).sum ≤ 1 at hle; omega

private theorem disj_borrowsMut_of_mem_lift {Ω : State} (hwf : PartialStateWF Ω) {A₀ A₁ : RegionAbs}
    (hA₀ : A₀ ∈ Ω.abs) (hA₁ : A₁ ∈ Ω.abs) (hne : A₀.absId ≠ A₁.absId) :
    ∀ p ∈ regionAbsBorrowMutTys A₀, ∀ q ∈ regionAbsBorrowMutTys A₁, p.1 ≠ q.1 := by
  rintro ⟨ℓ, τ₀⟩ hp ⟨ℓ', τ₁⟩ hq heq; simp only at heq; subst heq
  have hcv : ∀ v : Val, ((activeBorrowMutTys v).map Prod.fst).count ℓ ≤ v.countBorrowMut ℓ := by
    intro v; induction v with
    | borrowMut ℓ' z ih =>
      simp only [activeBorrowMutTys, Val.countBorrowMut, List.map_cons, List.map_nil, List.count_cons,
        List.count_nil, Nat.zero_add]
      split <;> simp_all <;> omega
    | pair _ _ ih₀ ih₁ => simp only [activeBorrowMutTys, List.map_append, List.count_append, Val.countBorrowMut]; omega
    | left _ _ ih | right _ _ ih | loanShr _ _ ih => exact ih
    | _ => simp [activeBorrowMutTys, Val.countBorrowMut]
  have hvs : ∀ vs : List Val, ((vs.flatMap activeBorrowMutTys).map Prod.fst).count ℓ ≤
      (vs.map (fun v => v.countBorrowMut ℓ)).sum := fun vs => by
    induction vs with
    | nil => simp
    | cons v vs ih =>
      simp only [List.flatMap_cons, List.map_append, List.count_append, List.map_cons, List.sum_cons]
      have := hcv v; omega
  have hc0 : 1 ≤ A₀.countBorrowMut ℓ :=
    Nat.lt_of_lt_of_le (List.count_pos_iff.mpr (List.mem_map_of_mem (f := Prod.fst) hp)) (hvs A₀.vals)
  have hc1 : 1 ≤ A₁.countBorrowMut ℓ :=
    Nat.lt_of_lt_of_le (List.count_pos_iff.mpr (List.mem_map_of_mem (f := Prod.fst) hq)) (hvs A₁.vals)
  have hsum := sum_two_le_map_lift (fun B => B.countBorrowMut ℓ)
    (List.Pairwise.of_map RegionAbs.absId (fun {_ _} h he => h (congrArg RegionAbs.absId he)) hwf.allUniqueAbs)
    hA₀ hA₁ (fun h => hne (congrArg RegionAbs.absId h))
  have hle := (hwf.uniqueBorrowMut ℓ).2.2.1
  change (Ω.abs.map fun B => B.countBorrowMut ℓ).sum ≤ 1 at hle; omega

private theorem mrg_lookupLoanDataVal_append_left_lift {s₁ s₂ : List (Loan × Ty)} {h₁ h₂ : List DataVal}
    {p : Loan × Ty} (hlen : h₁.length = s₁.length) (hmem : p ∈ s₁) :
    lookupLoanDataVal (((s₁ ++ s₂).map toTypedSlot_lift).zip (h₁ ++ h₂)) (toTypedSlot_lift p) =
      lookupLoanDataVal ((s₁.map toTypedSlot_lift).zip h₁) (toTypedSlot_lift p) := by
  induction s₁ generalizing h₁ with
  | nil => cases hmem
  | cons hd tl ih =>
    cases h₁ with | nil => cases hlen | cons hv h₁ =>
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
    simp only [List.cons_append, List.map_cons, List.zip_cons_cons, lookupLoanDataVal, List.findSome?_cons]
    rcases List.mem_cons.mp hmem with rfl | hmem
    · simp
    · by_cases heq : toTypedSlot_lift hd = toTypedSlot_lift p
      · simp [heq]
      · simp only [beq_false_of_ne heq, Bool.false_eq_true, ↓reduceIte]; exact ih hlen hmem

private theorem mrg_lookupLoanDataVal_append_right_lift {s₁ s₂ : List (Loan × Ty)} {h₁ h₂ : List DataVal}
    {p : Loan × Ty} (hlen : h₁.length = s₁.length) (hnot : p.1 ∉ s₁.map Prod.fst) :
    lookupLoanDataVal (((s₁ ++ s₂).map toTypedSlot_lift).zip (h₁ ++ h₂)) (toTypedSlot_lift p) =
      lookupLoanDataVal ((s₂.map toTypedSlot_lift).zip h₂) (toTypedSlot_lift p) := by
  induction s₁ generalizing h₁ with
  | nil => cases h₁ with | nil => rfl | cons _ _ => cases hlen
  | cons hd tl ih =>
    cases h₁ with | nil => cases hlen | cons hv h₁ =>
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
    simp only [List.map_cons, List.mem_cons, not_or] at hnot
    have hne : toTypedSlot_lift hd ≠ toTypedSlot_lift p := fun h =>
      hnot.1 (by simpa [toTypedSlot_lift] using (congrArg Prod.fst h).symm)
    simp only [List.cons_append, List.map_cons, List.zip_cons_cons, lookupLoanDataVal, List.findSome?_cons,
      beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte]
    exact ih hlen hnot.2

private def mergeLoans_lift (ls₁ ls₂ : List Loan) : List Loan :=
  ls₂.foldr (fun ℓ acc => if ℓ ∈ acc then acc else ℓ :: acc) ls₁

private theorem mem_mergeLoans_lift {ls₁ ls₂ : List Loan} {ℓ : Loan} :
    ℓ ∈ mergeLoans_lift ls₁ ls₂ ↔ ℓ ∈ ls₁ ∨ ℓ ∈ ls₂ := by
  induction ls₂ with
  | nil => simp [mergeLoans_lift]
  | cons hd tl ih =>
    dsimp only [mergeLoans_lift, List.foldr_cons]; split <;> simp only [List.mem_cons]
    · constructor
      · intro h; rcases ih.mp h with h₁ | h₂; exact .inl h₁; exact .inr (.inr h₂)
      · rintro (h₁ | (rfl | h₂)); exact ih.mpr (.inl h₁); exact ‹_›; exact ih.mpr (.inr h₂)
    · constructor
      · rintro (rfl | h); exact .inr (.inl rfl); rcases ih.mp h with h₁ | h₂; exact .inl h₁; exact .inr (.inr h₂)
      · rintro (h₁ | (rfl | h₂)); exact .inr (ih.mpr (.inl h₁)); exact .inl rfl; exact .inr (ih.mpr (.inr h₂))

private theorem mergeLoans_nodup_lift {ls₁ ls₂ : List Loan} (h₁ : ls₁.Nodup) :
    (mergeLoans_lift ls₁ ls₂).Nodup := by
  induction ls₂ with
  | nil => exact h₁
  | cons hd tl ih =>
    dsimp only [mergeLoans_lift, List.foldr_cons]; split
    · exact ih
    · exact List.nodup_cons.mpr ⟨‹_›, ih⟩

private theorem shrTokBag_merge_lift {γt : LLBC.ThreadId} {L : Loan → LLBC.Loan} {S : ShrCtx}
    {f₁ f₂ : FracMap} {ls₁ ls₂ : List Loan}
    (hn₁ : ls₁.Nodup) (hn₂ : ls₂.Nodup)
    (hcov₁ : ∀ ℓ, (f₁ ℓ).isSome = Bool.true → ℓ ∈ ls₁)
    (hcov₂ : ∀ ℓ, (f₂ ℓ).isSome = Bool.true → ℓ ∈ ls₂) :
    shrTokBag (GF := GF) γt L S f₁ ls₁ ∗ shrTokBag γt L S f₂ ls₂ ⊢
      shrTokBag γt L S (FracMap.add f₁ f₂) (mergeLoans_lift ls₁ ls₂) := by
  have hnd := mergeLoans_nodup_lift hn₁ (ls₂ := ls₂)
  iintro ⟨H₁, H₂⟩
  iapply (shrTokBag_add γt L S f₁ f₂ (mergeLoans_lift ls₁ ls₂)).mpr
  isplitl [H₁]
  · iapply (shrTokBag_relist hn₁ hnd hcov₁ fun ℓ hs => mem_mergeLoans_lift.mpr (.inl (hcov₁ ℓ hs))).1 $$ H₁
  · iapply (shrTokBag_relist hn₂ hnd hcov₂ fun ℓ hs => mem_mergeLoans_lift.mpr (.inr (hcov₂ ℓ hs))).1 $$ H₂

private theorem mrg_lookupLoanDataVal_zip_map_lift (xs : List (Loan × Ty)) (f : (Loan × DataTy) → DataVal)
    (hnd : (xs.map Prod.fst).Nodup) {p : Loan × Ty} (hp : p ∈ xs) :
    lookupLoanDataVal ((xs.map toTypedSlot_lift).zip (xs.map (fun q => f (toTypedSlot_lift q)))) (toTypedSlot_lift p) =
      f (toTypedSlot_lift p) := by
  induction xs with
  | nil => cases hp
  | cons hd tl ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_cons] at hnd hp
    simp only [List.map_cons, List.zip_cons_cons, lookupLoanDataVal, List.findSome?_cons]
    rcases hp with rfl | hp
    · simp
    · have hne : toTypedSlot_lift hd ≠ toTypedSlot_lift p := fun h =>
        hnd.1 ((by simpa [toTypedSlot_lift] using (congrArg Prod.fst h).symm) ▸ List.mem_map_of_mem hp)
      simp only [beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte]
      exact ih hnd.2 hp

private theorem mem_regionAbsLoanMutTys_containsLoanMut_lift {A : RegionAbs} {p : Loan × Ty}
    (hp : p ∈ regionAbsLoanMutTys A) : A.containsLoanMut p.1 = Bool.true := by
  simp only [regionAbsLoanMutTys, List.mem_flatMap] at hp
  rcases hp with ⟨w, hw, hpw⟩
  have hcw : ∀ v : Val, p ∈ activeLoanMutTys v → v.containsLoanMut p.1 = Bool.true := fun v hv => by
    induction v <;> simp_all [activeLoanMutTys, Val.containsLoanMut]
    · rcases hv with h | h <;> simp [*]
  exact List.any_eq_true.mpr ⟨w, hw, hcw w hpw⟩

private theorem mem_regionAbsBorrowMutTys_containsBorrowMut_lift {A : RegionAbs} {p : Loan × Ty}
    (hp : p ∈ regionAbsBorrowMutTys A) : A.containsBorrowMut p.1 = Bool.true := by
  simp only [regionAbsBorrowMutTys, List.mem_flatMap] at hp
  rcases hp with ⟨w, hw, hpw⟩
  have hcw : ∀ v : Val, p ∈ activeBorrowMutTys v → v.containsBorrowMut p.1 = Bool.true := fun v hv => by
    induction v <;> simp_all [activeBorrowMutTys, Val.containsBorrowMut]
    · rcases hv with h | h <;> simp [*]
  exact List.any_eq_true.mpr ⟨w, hw, hcw w hpw⟩

private theorem MergeAbs.merge_ext_props_lift {A₀ A₁ A : RegionAbs} {ℓ : Loan}
    (hmerge : MergeAbs A₀ A₁ A)
    (hnlm₀ : A₀.containsLoanMut ℓ = Bool.false)
    (hnls₀ : A₀.containsLoanShr ℓ = Bool.false) :
    (∀ w ∈ A.vals, w ∈ A₀.vals ∨ w ∈ A₁.vals) ∧
    (A₀.containsBorrowMut ℓ = Bool.true ∨ A₁.containsBorrowMut ℓ = Bool.true →
      A.containsBorrowMut ℓ = Bool.true) ∧
    (A₀.containsBorrowShrRes ℓ = Bool.true ∨ A₁.containsBorrowShrRes ℓ = Bool.true →
      A.containsBorrowShrRes ℓ = Bool.true) := by
  induction hmerge with
  | union A₀ A₁ absId =>
    refine ⟨fun w hw => List.mem_append.mp hw, ?_, ?_⟩
    · intro h; simp only [RegionAbs.containsBorrowMut, List.any_append, Bool.or_eq_true]; exact h
    · intro h; simp only [RegionAbs.containsBorrowShrRes, List.any_append, Bool.or_eq_true]; exact h
  | @mutCancel A₀ A₁ A ℓ_c τ pre₀ suf₀ pre₁ suf₁ hvals₀ hvals₁ _ ih =>
    have hne : (ℓ == ℓ_c) = Bool.false := by
      cases hEq : ℓ == ℓ_c
      · rfl
      · have hcon : A₀.containsLoanMut ℓ = Bool.true := by
          simp [RegionAbs.containsLoanMut, hvals₀, Val.containsLoanMut, hEq]
        rw [hnlm₀] at hcon; cases hcon
    have hnlm₀' : ({ A₀ with vals := pre₀ ++ suf₀ } : RegionAbs).containsLoanMut ℓ = Bool.false := by
      cases hc : ({ A₀ with vals := pre₀ ++ suf₀ } : RegionAbs).containsLoanMut ℓ
      · rfl
      · simp only [RegionAbs.containsLoanMut, List.any_eq_true] at hc
        obtain ⟨u, hu, hu_con⟩ := hc
        have hmem : u ∈ A₀.vals := by rw [hvals₀]; rcases List.mem_append.mp hu with h | h <;> simp [h]
        have hcon : A₀.containsLoanMut ℓ = Bool.true := List.any_eq_true.mpr ⟨u, hmem, hu_con⟩
        rw [hnlm₀] at hcon; cases hcon
    have hnls₀' : ({ A₀ with vals := pre₀ ++ suf₀ } : RegionAbs).containsLoanShr ℓ = Bool.false := by
      cases hc : ({ A₀ with vals := pre₀ ++ suf₀ } : RegionAbs).containsLoanShr ℓ
      · rfl
      · simp only [RegionAbs.containsLoanShr, List.any_eq_true] at hc
        obtain ⟨u, hu, hu_con⟩ := hc
        have hmem : u ∈ A₀.vals := by rw [hvals₀]; rcases List.mem_append.mp hu with h | h <;> simp [h]
        have hcon : A₀.containsLoanShr ℓ = Bool.true := List.any_eq_true.mpr ⟨u, hmem, hu_con⟩
        rw [hnls₀] at hcon; cases hcon
    obtain ⟨ih_mem, ih_bm, ih_bs⟩ := ih hnlm₀' hnls₀'
    refine ⟨?_, ?_, ?_⟩
    · intro w hw
      rcases ih_mem w hw with h₀ | h₁
      · left; rw [hvals₀]; rcases List.mem_append.mp h₀ with h | h <;> simp [h]
      · right; rw [hvals₁]; rcases List.mem_append.mp h₁ with h | h <;> simp [h]
    · intro hbor
      apply ih_bm
      rcases hbor with h₀ | h₁
      · left
        simp only [RegionAbs.containsBorrowMut, hvals₀, List.any_append, List.any_cons, List.any_nil,
          Val.containsBorrowMut, Bool.or_false] at h₀ ⊢
        exact h₀
      · right
        simp only [RegionAbs.containsBorrowMut, hvals₁, List.any_append, List.any_cons, List.any_nil,
          Val.containsBorrowMut, hne, Bool.or_false] at h₁ ⊢
        exact h₁
    · intro hbor
      apply ih_bs
      rcases hbor with h₀ | h₁
      · left
        simp only [RegionAbs.containsBorrowShrRes, hvals₀, List.any_append, List.any_cons, List.any_nil,
          Val.containsBorrowShrRes, Bool.or_false] at h₀ ⊢
        exact h₀
      · right
        simp only [RegionAbs.containsBorrowShrRes, hvals₁, List.any_append, List.any_cons, List.any_nil,
          Val.containsBorrowShrRes, Bool.or_false] at h₁ ⊢
        exact h₁
  | @sharedCancel A₀ A₁ A ℓ_c _ v pre₁ suf₁ hloan hvals₁ _ ih =>
    have hne : (ℓ == ℓ_c) = Bool.false := by
      cases hEq : ℓ == ℓ_c
      · rfl
      · have hcon : A₀.containsLoanShr ℓ = Bool.true :=
          List.any_eq_true.mpr ⟨.loanShr ℓ_c v, hloan, by simp [Val.containsLoanShr, hEq]⟩
        rw [hnls₀] at hcon; cases hcon
    obtain ⟨ih_mem, ih_bm, ih_bs⟩ := ih hnlm₀ hnls₀
    refine ⟨?_, ?_, ?_⟩
    · intro w hw
      rcases ih_mem w hw with h₀ | h₁
      · exact Or.inl h₀
      · right; rw [hvals₁]; rcases List.mem_append.mp h₁ with h | h <;> simp [h]
    · intro hbor
      apply ih_bm
      rcases hbor with h₀ | h₁
      · exact Or.inl h₀
      · right
        simp only [RegionAbs.containsBorrowMut, hvals₁, List.any_append, List.any_cons, List.any_nil,
          Val.containsBorrowMut, Bool.or_false] at h₁ ⊢
        exact h₁
    · intro hbor
      apply ih_bs
      rcases hbor with h₀ | h₁
      · exact Or.inl h₀
      · right
        simp only [RegionAbs.containsBorrowShrRes, hvals₁, List.any_append, List.any_cons, List.any_nil,
          Val.containsBorrowShrRes, hne, Bool.or_false] at h₁ ⊢
        exact h₁
  | projCancel _ _ _ _ _ ih =>
    simpa only [RegionAbs.containsLoanMut, RegionAbs.containsLoanShr,
      RegionAbs.containsBorrowMut, RegionAbs.containsBorrowShrRes] using ih hnlm₀ hnls₀

private theorem mrg_loansMutData_eq_map_lift (A : RegionAbs) :
    A.loansMutData = (regionAbsLoanMutTys A).map toTypedSlot_lift := by
  have hval : ∀ w : Val, w.activeLoansMutData = (activeLoanMutTys w).map toTypedSlot_lift := fun w => by
    induction w <;> simp [Val.activeLoansMutData, activeLoanMutTys, toTypedSlot_lift, *]
  simp only [RegionAbs.loansMutData, regionAbsLoanMutTys]
  induction A.vals with
  | nil => rfl
  | cons w ws ih => simp [hval, ih]

private theorem mrg_loansMutData_length_lift (A : RegionAbs) :
    A.loansMutData.length = A.numLoansMut := by
  rw [mrg_loansMutData_eq_map_lift, List.length_map, regionAbsLoanMutTys_length]

private theorem mrg_borrowsMutData_eq_map_lift (A : RegionAbs) :
    A.borrowsMutData = (regionAbsBorrowMutTys A).map toTypedSlot_lift := by
  have hval : ∀ w : Val, w.activeBorrowsMutData = (activeBorrowMutTys w).map toTypedSlot_lift := fun w => by
    induction w <;> simp [Val.activeBorrowsMutData, activeBorrowMutTys, toTypedSlot_lift, *]
  simp only [RegionAbs.borrowsMutData, regionAbsBorrowMutTys]
  induction A.vals with
  | nil => rfl
  | cons w ws ih => simp [hval, ih]

private theorem mrg_borrowsMutData_length_lift (A : RegionAbs) :
    A.borrowsMutData.length = A.numBorrowsMut := by
  rw [mrg_borrowsMutData_eq_map_lift, List.length_map, regionAbsBorrowMutTys_length]

private theorem slotListSep_congr_lift
    {P Q : (Loan × Ty) → DataVal → IProp GF} {xs : List (Loan × Ty)} {ys : List DataVal}
    (h : ∀ x ∈ xs, ∀ y, P x y ⊢ Q x y) :
    slotListSep_lift P xs ys ⊢ slotListSep_lift Q xs ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> exact .rfl
  | cons x xs ih =>
    cases ys with
    | nil => exact .rfl
    | cons y ys =>
      dsimp only [slotListSep_lift]
      exact BI.sep_mono (h x List.mem_cons_self y) (ih fun a ha => h a (List.mem_cons_of_mem _ ha))

private theorem MergeAbs.vals_symBs_perm_lift {A₀ A₁ A : RegionAbs} (hm : MergeAbs A₀ A₁ A) :
    (A.vals.flatMap valAllSymBs).Perm (A₀.vals.flatMap valAllSymBs ++ A₁.vals.flatMap valAllSymBs) := by
  induction hm with
  | union _ _ _ => simp only [List.flatMap_append]; exact .refl _
  | @mutCancel A₀ A₁ A ℓ τ pre₀ suf₀ pre₁ suf₁ hvals₀ hvals₁ _ ih =>
    have h0 : A₀.vals.flatMap valAllSymBs = (pre₀ ++ suf₀).flatMap valAllSymBs := by
      simp [hvals₀, List.flatMap_append, valAllSymBs]
    have h1 : A₁.vals.flatMap valAllSymBs = (pre₁ ++ suf₁).flatMap valAllSymBs := by
      simp [hvals₁, List.flatMap_append, valAllSymBs]
    rw [h0, h1]; exact ih
  | @sharedCancel A₀ A₁ A ℓ τ v pre₁ suf₁ _ hvals₁ _ ih =>
    have h1 : A₁.vals.flatMap valAllSymBs = (pre₁ ++ suf₁).flatMap valAllSymBs := by
      simp [hvals₁, List.flatMap_append, valAllSymBs]
    rw [h1]; exact ih
  | projCancel _ _ _ _ _ ih => exact ih

private theorem mrg_containsProjsLoan_imp_lift {A₀ A₁ A : RegionAbs} (hm : MergeAbs A₀ A₁ A)
    {ℓ : Loan} :
    A₀.containsProjsLoan ℓ = Bool.true ∨ A₁.containsProjsLoan ℓ = Bool.true →
      A.containsProjsLoan ℓ = Bool.true := by
  induction hm with
  | union _ _ _ =>
    intro h; simp only [RegionAbs.containsProjsLoan, List.any_append, Bool.or_eq_true]; exact h
  | mutCancel _ _ _ ih | sharedCancel _ _ _ ih => exact ih
  | projCancel hp₀ hp₁ _ _ _ ih =>
    intro h; apply ih
    rcases h with h0 | h1
    · left; simpa only [RegionAbs.containsProjsLoan, hp₀, List.any_append,
        List.any_cons, List.any_nil, AbsProj.containsLoan, Bool.or_false] using h0
    · right; simpa only [RegionAbs.containsProjsLoan, hp₁, List.any_append,
        List.any_cons, List.any_nil, AbsProj.containsLoan, Bool.or_false] using h1

private theorem MergeAbs.projs_mem_imp_lift {A₀ A₁ A : RegionAbs} (hm : MergeAbs A₀ A₁ A)
    {p : AbsProj} (hp : p ∈ A.projs) : p ∈ A₀.projs ∨ p ∈ A₁.projs := by
  obtain ⟨_, _, _, hp₀, hp₁, hpA, _⟩ := mergeAbs_proj_partition hm
  rcases List.mem_append.mp (hpA.subset hp) with h₀ | h₁
  · exact .inl (hp₀.symm.subset (List.mem_append_right _ h₀))
  · exact .inr (hp₁.symm.subset (List.mem_append_right _ h₁))

private theorem MergeAbs.vals_mem_imp_lift {A₀ A₁ A : RegionAbs} (hm : MergeAbs A₀ A₁ A) :
    ∀ w ∈ A.vals, w ∈ A₀.vals ∨ w ∈ A₁.vals := by
  induction hm with
  | union _ _ _ => intro w hw; exact List.mem_append.mp hw
  | @mutCancel A₀ A₁ A ℓ τ pre₀ suf₀ pre₁ suf₁ hvals₀ hvals₁ _ ih =>
    intro w hw
    rcases ih w hw with h0 | h1
    · rw [hvals₀]; rcases List.mem_append.mp h0 with h | h
      · exact .inl (List.mem_append_left _ (List.mem_append_left _ h))
      · exact .inl (List.mem_append_right _ h)
    · rw [hvals₁]; rcases List.mem_append.mp h1 with h | h
      · exact .inr (List.mem_append_left _ (List.mem_append_left _ h))
      · exact .inr (List.mem_append_right _ h)
  | @sharedCancel A₀ A₁ A ℓ τ v pre₁ suf₁ _ hvals₁ _ ih =>
    intro w hw
    rcases ih w hw with h0 | h1
    · exact .inl h0
    · rw [hvals₁]; rcases List.mem_append.mp h1 with h | h
      · exact .inr (List.mem_append_left _ (List.mem_append_left _ h))
      · exact .inr (List.mem_append_right _ h)
  | projCancel _ _ _ _ _ ih => exact ih

private theorem MergeAbs.waitsOn_nil_lift {A₀ A₁ A : RegionAbs} (hm : MergeAbs A₀ A₁ A)
    (hw₀ : A₀.waitsOn = []) (hw₁ : A₁.waitsOn = []) : A.waitsOn = [] := by
  induction hm with
  | union => simp [hw₀, hw₁, dedupAbsIdsAux]
  | mutCancel _ _ _ ih => exact ih hw₀ hw₁
  | sharedCancel _ _ _ ih => exact ih hw₀ hw₁
  | projCancel _ _ _ _ _ ih => exact ih hw₀ hw₁

private theorem ownAbsEntryNested_getBack_lift
    {γt : LLBC.ThreadId} {M : CoPset} {L : Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx} {ρ : SemEnv Eff}
    {ctx : NestedResCtx GF} {q_req f_out : FracMap} {A : RegionAbs}
    {extraOuts extraIn : List (AbsId × (List DataVal → IProp GF))}
    {extraShrOuts extraShrIn : List (AbsId × IProp GF)} :
    OwnAbsEntryNested (GF := GF) γt M L S S_sym ρ ctx q_req f_out A extraOuts extraIn
        extraShrOuts extraShrIn ⊢
      OwnAbsEntryNested γt M L S S_sym ρ ctx q_req f_out A extraOuts extraIn
        extraShrOuts extraShrIn ∗
      ⌜(ρ.getBack A.absId).isSome = Bool.true⌝ := by
  refine (BI.and_intro .rfl ?_).trans BI.persistent_and_sep_mp
  dsimp only [OwnAbsEntryNested]
  cases A.isStatic <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · iintro ⟨_, %v_back, %rawHeld, %appliedTable, %projShrHeld, %projMutHeld, %resHeld, ⟨%hl, _⟩, _⟩
    ipureintro; simp [hl]
  · iintro ⟨_, %v_back, %hl, _⟩
    ipureintro; simp [hl]

private def listZipSep_lift4 {α β : Type _} (P : α → β → IProp GF) : List α → List β → IProp GF
  | a :: xs, b :: ys => iprop(P a b ∗ listZipSep_lift4 P xs ys)
  | _, _ => iprop(emp)

private theorem listZipSep_append_lift4 {α β : Type _} (P : α → β → IProp GF) :
    ∀ {xs₀ xs₁ : List α} {ys₀ ys₁ : List β}, ys₀.length = xs₀.length →
      listZipSep_lift4 P (xs₀ ++ xs₁) (ys₀ ++ ys₁) ⊣⊢
        listZipSep_lift4 P xs₀ ys₀ ∗ listZipSep_lift4 P xs₁ ys₁
  | [], _, [], _, _ => BI.emp_sep.symm
  | a :: xs₀, xs₁, b :: ys₀, ys₁, hlen => by
    dsimp only [List.cons_append, listZipSep_lift4]
    have ih := listZipSep_append_lift4 P (xs₀ := xs₀) (xs₁ := xs₁) (ys₀ := ys₀) (ys₁ := ys₁) (by simpa using hlen)
    exact (BI.sep_congr_right ih).trans BI.sep_assoc.symm

private theorem listZipSep_map_perm_lift4 {α β : Type _} (P : α → β → IProp GF) (f : α → β) :
    ∀ {xs ys : List α}, xs.Perm ys →
      listZipSep_lift4 P xs (xs.map f) ⊢ listZipSep_lift4 P ys (ys.map f)
  | _, _, .nil => .rfl
  | _ :: _, _ :: _, .cons _ h => BI.sep_mono .rfl (listZipSep_map_perm_lift4 P f h)
  | _ :: _ :: _, _, .swap _ _ _ => BI.sep_left_comm.mp
  | _, _, .trans h₁ h₂ => (listZipSep_map_perm_lift4 P f h₁).trans (listZipSep_map_perm_lift4 P f h₂)

private theorem listZipSep_congr_elem_lift4 {α β : Type _} (P Q : α → β → IProp GF) :
    ∀ {xs : List α} {ys : List β},
      (∀ a ∈ xs, ∀ b, P a b = Q a b) →
      listZipSep_lift4 P xs ys = listZipSep_lift4 Q xs ys
  | [], _, _ | _ :: _, [], _ => rfl
  | x :: xs, y :: ys, h => by
    dsimp only [listZipSep_lift4]
    rw [h x List.mem_cons_self y, listZipSep_congr_elem_lift4 P Q (fun a ha b => h a (List.mem_cons_of_mem _ ha) b)]

private theorem mem_zip_map_eq_lift4 {α β : Type _} {f : α → β} :
    ∀ {xs : List α} {a : α} {b : β}, (a, b) ∈ xs.zip (xs.map f) → b = f a
  | x :: xs, a, b, h => by
    simp only [List.map_cons, List.zip_cons_cons, List.mem_cons] at h
    rcases h with h | h
    · cases h; rfl
    · exact mem_zip_map_eq_lift4 h

private theorem list_map_of_zip_perm_lift4 {α β : Type _} {f : α → β}
    {xs ys : List α} {hvs : List β} (hlen : hvs.length = ys.length)
    (hp : (xs.zip (xs.map f)).Perm (ys.zip hvs)) : hvs = ys.map f := by
  refine List.ext_getElem (by simp [hlen]) fun i hi₁ hi₂ => ?_
  have hmem : (ys[i], hvs[i]) ∈ ys.zip hvs :=
    List.mem_iff_getElem.mpr ⟨i, by simp [hlen]; omega, by simp⟩
  have hmem' := hp.symm.subset hmem
  simpa [List.getElem_map] using mem_zip_map_eq_lift4 hmem'

private def mutBorrowAtom_lift4 (γt : LLBC.ThreadId) (L : Loan → LLBC.Loan)
    (ctx : NestedResCtx GF) (p : Loan × Ty) (hv : DataVal) : IProp GF :=
  if isNestedMutSlot p.2 then
    iprop(∃ (v_new : LLBC.Val) (shr_new : ShrList),
      (L p.1 ↦mut[γt] v_new) ∗ symRawShrTokBag γt shr_new ∗ ctx.resBor p.1 v_new shr_new ∗
      ⌜SymTyMatchesOwn p.2 v_new hv ∧ SymShrTokMatch shr_new (symShrLeaves p.2 v_new hv)⌝)
  else
    iprop(∃ (v_out_llbc : LLBC.Val),
      (L p.1 ↦mut[γt] v_out_llbc) ∗ ⌜OwnPlainValTy p.2 v_out_llbc hv⌝)

private theorem absMutBorrowOutputsNested_eq_listZipSep_lift4 {γt : LLBC.ThreadId}
    {L : Loan → LLBC.Loan} {ctx : NestedResCtx GF} :
    ∀ {slots : List (Loan × Ty)} {hvs : List DataVal},
      hvs.length = slots.length →
      absMutBorrowOutputsNested (GF := GF) γt L ctx slots hvs =
        listZipSep_lift4 (mutBorrowAtom_lift4 γt L ctx) slots hvs
  | [], [], _ => rfl
  | (ℓ, τ) :: rest, hv :: hvs, hlen => by
    dsimp only [absMutBorrowOutputsNested, listZipSep_lift4, mutBorrowAtom_lift4]
    rw [absMutBorrowOutputsNested_eq_listZipSep_lift4 (by simpa using hlen)]
    by_cases hn : isNestedMutSlot τ = Bool.true <;> simp [hn]

private theorem mutBorrow_canc_to_loanInputs_lift4 {γt : LLBC.ThreadId} {L : Loan → LLBC.Loan}
    {ctx : NestedResCtx GF} :
    ∀ {slots : List (Loan × Ty)} {hvs : List DataVal},
      hvs.length = slots.length →
      listZipSep_lift4 (mutBorrowAtom_lift4 (GF := GF) γt L ctx) slots hvs ⊢
        ∃ nestedIns, absMutLoanInputsNested γt L slots hvs nestedIns
  | [], [], _ => by
    dsimp only [listZipSep_lift4]; iintro _
    iexists []; dsimp only [absMutLoanInputsNested]; ipureintro; trivial
  | (ℓ, τ) :: rest, hv :: hvs, hlen => by
    dsimp only [listZipSep_lift4, mutBorrowAtom_lift4]
    iintro ⟨Hhd, Htl⟩
    icases (mutBorrow_canc_to_loanInputs_lift4 (by simpa using hlen)) $$ Htl with ⟨%ns', Hns'⟩
    by_cases hn : isNestedMutSlot τ = Bool.true
    · irevert Hhd; simp only [hn, ↓reduceIte]; iintro Hhd
      icases Hhd with ⟨%v_new, %shr_new, Hpt, Hbag, _, %Hp⟩
      iexists (v_new, shr_new) :: ns'
      dsimp only [absMutLoanInputsNested]; simp only [hn, ↓reduceIte]
      isplitl [Hpt Hbag]
      · iframe Hpt Hbag; ipureintro; exact Hp
      · iexact Hns'
    · irevert Hhd; simp only [hn, Bool.false_eq_true, ↓reduceIte]; iintro Hhd
      iexists ns'
      dsimp only [absMutLoanInputsNested]; simp only [hn, Bool.false_eq_true, ↓reduceIte]
      isplitl [Hhd]; · iexact Hhd
      · iexact Hns'

private theorem absMutLoanInputsNested_append_intro_lift4 {γt : LLBC.ThreadId}
    {L : Loan → LLBC.Loan} {ctx : NestedResCtx GF} :
    ∀ {slots₀ slots₁ : List (Loan × Ty)} {hvs₀ hvs₁ : List DataVal}
      {ns₀ ns₁ : List (LLBC.Val × ShrList)},
      hvs₀.length = slots₀.length →
      absMutLoanInputsNested (GF := GF) γt L slots₀ hvs₀ ns₀ ∗
        absMutLoanInputsNested γt L slots₁ hvs₁ ns₁ ⊢
        absMutLoanInputsNested γt L (slots₀ ++ slots₁) (hvs₀ ++ hvs₁) (ns₀ ++ ns₁) ∗
        (absNestedLoanResiduals ctx (slots₀ ++ slots₁) (hvs₀ ++ hvs₁) (ns₀ ++ ns₁) -∗
          absNestedLoanResiduals ctx slots₀ hvs₀ ns₀ ∗
          absNestedLoanResiduals ctx slots₁ hvs₁ ns₁)
  | [], slots₁, [], hvs₁, ns₀, ns₁, _ => by
    cases ns₀ with
    | nil =>
      simp only [List.nil_append]
      iintro ⟨_, H1⟩; isplitl [H1]; · iexact H1
      · iintro Hres; isplitr [Hres]; · (dsimp only [absNestedLoanResiduals]; ipureintro; trivial)
        · iexact Hres
    | cons _ _ =>
      dsimp only [absMutLoanInputsNested]
      iintro ⟨Hbot, _⟩; icases Hbot with %hf; exact False.elim hf
  | (ℓ, τ) :: s₀, s₁, hv :: hvs₀, hvs₁, ns₀, ns₁, hlen => by
    have ih := fun n0 => absMutLoanInputsNested_append_intro_lift4 (γt := γt) (L := L) (ctx := ctx)
      (slots₀ := s₀) (slots₁ := s₁) (hvs₀ := hvs₀) (hvs₁ := hvs₁) (ns₀ := n0) (ns₁ := ns₁) (by simpa using hlen)
    by_cases hn : isNestedMutSlot τ = Bool.true
    · cases ns₀ with
      | nil =>
        simp only [absMutLoanInputsNested, hn, ↓reduceIte]
        iintro ⟨Hbot, _⟩; icases Hbot with %hf; exact False.elim hf
      | cons p ns₀' =>
        rcases p with ⟨v_gb, shr_gb⟩
        simp only [List.cons_append, absMutLoanInputsNested, hn, ↓reduceIte]
        iintro ⟨⟨Hp, H0⟩, H1⟩
        ihave Hrec := (ih ns₀') $$ [H0 H1]; · iframe H0 H1
        icases Hrec with ⟨Hrest, Hwand⟩
        isplitl [Hp Hrest]; · iframe Hp Hrest
        iintro Hres
        irevert Hres; simp only [absNestedLoanResiduals, hn, ↓reduceIte]; iintro ⟨Hr0, Hrt⟩
        ihave Hw := Hwand $$ Hrt
        icases Hw with ⟨Hr0', Hr1⟩
        isplitl [Hr0 Hr0']; · iframe Hr0 Hr0'
        · iexact Hr1
    · simp only [List.cons_append, absMutLoanInputsNested, hn, Bool.false_eq_true, ↓reduceIte]
      iintro ⟨⟨Hp, H0⟩, H1⟩
      ihave Hrec := (ih ns₀) $$ [H0 H1]; · iframe H0 H1
      icases Hrec with ⟨Hrest, Hwand⟩
      isplitl [Hp Hrest]; · iframe Hp Hrest
      iintro Hres
      irevert Hres; simp only [absNestedLoanResiduals, hn, Bool.false_eq_true, ↓reduceIte]; iintro Hres
      iapply Hwand $$ Hres

private theorem absMutLoanInputsNested_append_elim_lift4 {γt : LLBC.ThreadId}
    {L : Loan → LLBC.Loan} {ctx : NestedResCtx GF} :
    ∀ {slots₀ slots₁ : List (Loan × Ty)} {hvs₀ hvs₁ : List DataVal}
      {ns : List (LLBC.Val × ShrList)},
      hvs₀.length = slots₀.length →
      absMutLoanInputsNested (GF := GF) γt L (slots₀ ++ slots₁) (hvs₀ ++ hvs₁) ns ⊢
        ∃ ns₀ ns₁,
          absMutLoanInputsNested γt L slots₀ hvs₀ ns₀ ∗
          absMutLoanInputsNested γt L slots₁ hvs₁ ns₁ ∗
          (absNestedLoanResiduals ctx slots₀ hvs₀ ns₀ -∗
            absNestedLoanResiduals ctx slots₁ hvs₁ ns₁ -∗
            absNestedLoanResiduals ctx (slots₀ ++ slots₁) (hvs₀ ++ hvs₁) ns)
  | [], slots₁, [], hvs₁, ns, _ => by
    simp only [List.nil_append]
    iintro H1; iexists [], ns
    isplitl []; · (dsimp only [absMutLoanInputsNested]; ipureintro; trivial)
    isplitl [H1]; · iexact H1
    · iintro _ Hres; iexact Hres
  | (ℓ, τ) :: s₀, s₁, hv :: hvs₀, hvs₁, ns, hlen => by
    by_cases hn : isNestedMutSlot τ = Bool.true
    · cases ns with
      | nil =>
        simp only [List.cons_append, absMutLoanInputsNested, hn, ↓reduceIte]
        iintro Hbot; icases Hbot with %hf; exact False.elim hf
      | cons p ns' =>
        rcases p with ⟨v_gb, shr_gb⟩
        simp only [List.cons_append, absMutLoanInputsNested, hn, ↓reduceIte]
        iintro ⟨Hp, Hrest⟩
        icases (absMutLoanInputsNested_append_elim_lift4 (ctx := ctx) (by simpa using hlen)) $$ Hrest with
          ⟨%ns₀, %ns₁, H0, H1, Hw⟩
        iexists (v_gb, shr_gb) :: ns₀, ns₁
        isplitl [Hp H0]; · dsimp only; iframe Hp H0
        isplitl [H1]; · iexact H1
        · iintro Hr0 Hr1
          irevert Hr0; simp only [absNestedLoanResiduals, hn, ↓reduceIte]
          iintro ⟨Hr0_hd, Hr0_tl⟩
          isplitl [Hr0_hd]; · iexact Hr0_hd
          · iapply Hw $$ Hr0_tl Hr1
    · simp only [List.cons_append, absMutLoanInputsNested, hn, Bool.false_eq_true, ↓reduceIte]
      iintro ⟨Hp, Hrest⟩
      icases (absMutLoanInputsNested_append_elim_lift4 (ctx := ctx) (by simpa using hlen)) $$ Hrest with
        ⟨%ns₀, %ns₁, H0, H1, Hw⟩
      iexists ns₀, ns₁
      isplitl [Hp H0]; · iframe Hp H0
      isplitl [H1]; · iexact H1
      · iintro Hr0 Hr1
        irevert Hr0; simp only [absNestedLoanResiduals, hn, Bool.false_eq_true, ↓reduceIte]
        iintro Hr0
        iapply Hw $$ Hr0 Hr1

private theorem absMutLoanInputsNested_perm_lift4 {γt : LLBC.ThreadId} {L : Loan → LLBC.Loan}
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

private theorem allInSlotData_eq_of_noTail_lift4 (edgeChildTys : AbsId → AbsId → List DataTy) {B : RegionAbs}
    (hw : B.waitsOn = []) (hnp : ∀ p ∈ B.projs, p.isPending = Bool.false) :
    B.allInSlotData edgeChildTys = B.inSlotData ∧ B.allOutSlotData = B.outSlotData := by
  have hpendIn : B.pendingProjLoansData = [] := by
    rw [RegionAbs.pendingProjLoansData, List.filterMap_eq_nil_iff]
    intro p hp; have hnp' := hnp p hp
    cases p with
    | pendingProjLoans _ _ _ => simp [AbsProj.isPending, AbsProj.isPendingProjLoans] at hnp'
    | _ => rfl
  have hpendOut : B.pendingProjBorrowsData = [] := by
    rw [RegionAbs.pendingProjBorrowsData, List.filterMap_eq_nil_iff]
    intro p hp; have hnp' := hnp p hp
    cases p with
    | pendingProjBorrows _ _ _ => simp [AbsProj.isPending, AbsProj.isPendingProjBorrows] at hnp'
    | _ => rfl
  have hch : B.childOutSlotData edgeChildTys = [] := by
    simp [RegionAbs.childOutSlotData, hw]
  exact ⟨by simp [RegionAbs.allInSlotData, hpendIn, hch], by simp [RegionAbs.allOutSlotData, hpendOut]⟩

private theorem list_map_lookupLoanDataVal_eq_lift4
    (ks : List (Loan × Ty)) (vs : List DataVal)
    (hnd : (ks.map Prod.fst).Nodup) (hlen : vs.length = ks.length) :
    vs = ks.map (fun p => lookupLoanDataVal ((ks.map toTypedSlot_lift).zip vs) (toTypedSlot_lift p)) := by
  have hun : ∀ (ls : List (Loan × DataTy)) (bs : List DataVal), (ls.map Prod.fst).Nodup →
      ∀ i (h1 : i < ls.length) (h2 : i < bs.length), lookupLoanDataVal (ls.zip bs) ls[i] = bs[i] := by
    intro ls bs hknd
    induction ls generalizing bs with
    | nil => intro i h1; cases h1
    | cons a ls ih =>
      intro i h1 h2
      cases bs with
      | nil => cases h2
      | cons b bs =>
        cases i with
        | zero => simp [lookupLoanDataVal]
        | succ i =>
          have hne : a ≠ ls[i]'(Nat.lt_of_succ_lt_succ h1) := fun heq => (List.nodup_cons.mp hknd).1 (by
            rw [heq]; exact List.mem_map_of_mem (List.getElem_mem _))
          dsimp only [lookupLoanDataVal, List.zip_cons_cons, List.getElem_cons_succ, List.findSome?_cons]
          simp only [beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte]
          exact ih bs (List.nodup_cons.mp hknd).2 i (Nat.lt_of_succ_lt_succ h1) (Nat.lt_of_succ_lt_succ h2)
  have hnd_t : ((ks.map toTypedSlot_lift).map Prod.fst).Nodup := by
    simpa [List.map_map, Function.comp_def, toTypedSlot_lift] using hnd
  refine List.ext_getElem (by simp [hlen]) fun i _ hi₂ => ?_
  have hi_ks : i < ks.length := by simp at hi₂; exact hi₂
  rw [List.getElem_map]
  have hres := hun (ks.map toTypedSlot_lift) vs hnd_t i (by simp; exact hi_ks) (by rw [hlen]; exact hi_ks)
  simpa [List.getElem_map] using hres.symm

private theorem MergeAbs.edgeOutTys_nil_lift4 {A₀ A₁ A : RegionAbs} (hm : MergeAbs A₀ A₁ A)
    (h0 : A₀.edgeOutTys = []) (h1 : A₁.edgeOutTys = []) : A.edgeOutTys = [] := by
  induction hm with
  | union => simp [h0, h1]
  | mutCancel _ _ _ ih | sharedCancel _ _ _ ih | projCancel _ _ _ _ _ ih => exact ih h0 h1

private theorem MergeAbs.noPureShr_eq_lift4 {A₀ A₁ A : RegionAbs} (hm : MergeAbs A₀ A₁ A) :
    A.noPureShr = (A₀.noPureShr || A₁.noPureShr) := by
  induction hm with
  | union => rfl
  | mutCancel _ _ _ ih | sharedCancel _ _ _ ih | projCancel _ _ _ _ _ ih => exact ih

private theorem MergeAbs.childOutTys_nil_lift4 {A₀ A₁ A : RegionAbs} (hm : MergeAbs A₀ A₁ A)
    (h0 : A₀.childOutTys = []) (h1 : A₁.childOutTys = []) : A.childOutTys = [] := by
  induction hm with
  | union =>
    simp only [RegionAbs.childOutTys, List.flatMap_append] at h0 h1 ⊢
    rw [h0, h1, List.append_nil]
  | mutCancel _ _ _ ih | sharedCancel _ _ _ ih | projCancel _ _ _ _ _ ih => exact ih h0 h1

private theorem ownAbsEntryNested_mergeAbs_lift
    {γt : LLBC.ThreadId} {E : CoPset} {L : Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx} {ρ : SemEnv Eff}
    {ctx : NestedResCtx GF}
    {q_req₀ f_out₀ q_req₁ f_out₁ : FracMap} {A₀ A₁ A : RegionAbs}
    {f₀ f₁ : BackClosure Eff}
    (hm : MergeAbs A₀ A₁ A)
    (hget₀ : ρ.getBack A₀.absId = some f₀) (hget₁ : ρ.getBack A₁.absId = some f₁)
    (hnoUncanc : ∀ ℓ, A₀.containsLoanMut ℓ = Bool.true → A₁.containsBorrowMut ℓ = Bool.true →
      A.containsLoanMut ℓ = Bool.false)
    (hnoUncancProj : ∀ σ τ₀ τ₁ R₀ R₁, AbsProj.projLoans σ τ₀ R₀ ∈ A₀.projs →
      AbsProj.projBorrows σ τ₁ R₁ ∈ A₁.projs →
      AbsProj.projLoans σ τ₀ R₀ ∉ A.projs ∧ AbsProj.projBorrows σ τ₁ R₁ ∉ A.projs)
    (hdisjProjBorrows : ∀ p ∈ A₀.projBorrowsData, ∀ q ∈ A₁.projBorrowsData, p.1 ≠ q.1)
    (huniqProjCancel : RegionAbs.uniqProjCancel A₀ A₁ = Bool.true)
    (hnd_in0 : A₀.projLoansData.Nodup) (hnd_in1 : A₁.projLoansData.Nodup)
    (hnd_out0 : A₀.projBorrowsData.Nodup) (hnd_out1 : A₁.projBorrowsData.Nodup)
    (hdisj_inProj : ∀ p ∈ A₀.projLoansData, ∀ q ∈ A₁.projLoansData, p.1 ≠ q.1)
    (hnd_lm₀ : ((regionAbsLoanMutTys A₀).map Prod.fst).Nodup)
    (hnd_lm₁ : ((regionAbsLoanMutTys A₁).map Prod.fst).Nodup)
    (hdisj_lm : ∀ p ∈ regionAbsLoanMutTys A₀, ∀ q ∈ regionAbsLoanMutTys A₁, p.1 ≠ q.1)
    (hnd_bm₀ : ((regionAbsBorrowMutTys A₀).map Prod.fst).Nodup)
    (hnd_bm₁ : ((regionAbsBorrowMutTys A₁).map Prod.fst).Nodup)
    (hdisj_bm : ∀ p ∈ regionAbsBorrowMutTys A₀, ∀ q ∈ regionAbsBorrowMutTys A₁, p.1 ≠ q.1)
    (hwaits₀ : A₀.waitsOn = []) (hwaits₁ : A₁.waitsOn = [])
    (hnop₀ : ∀ p ∈ A₀.projs, p.isPending = Bool.false)
    (hnop₁ : ∀ p ∈ A₁.projs, p.isPending = Bool.false)
    (hctx₀ : ctx.childTys A₀.absId = []) (hctx₁ : ctx.childTys A₁.absId = []) :
    let back : BackClosure Eff := fun inVals =>
      let inTable := A.inSlotData.zip inVals
      let argsFor₁ := A₁.inSlotData.map (lookupSlotDataVal inTable)
      LeanDev.ITree.ITree.bind (f₁ argsFor₁) fun outVals₁ =>
        let outTable₁ := A₁.outSlotData.zip outVals₁
        let argsFor₀ := A₀.inSlotData.map
          (lookupSlotDataVal (cancelProjOutTable A₀ A₁ outTable₁ ++ outTable₁ ++ inTable))
        LeanDev.ITree.ITree.bind (f₀ argsFor₀) fun outVals₀ =>
          let outTable₀ := A₀.outSlotData.zip outVals₀
          let mergedOutVals := A.outSlotData.map (lookupSlotDataVal (outTable₀ ++ outTable₁))
          LeanDev.ITree.ITree.ret mergedOutVals
    let ρ' := ρ.setBack A.absId back
    let c : FracMap := fun ℓ => if A.containsTopBorrowShrRes ℓ = Bool.true then none else f_out₁ ℓ
    let keep₁ : FracMap := fun ℓ => if A.containsTopBorrowShrRes ℓ = Bool.true then f_out₁ ℓ else none
    OwnAbsEntryNested (GF := GF) γt E L S S_sym ρ ctx q_req₀ f_out₀ A₀ [] [] [] [] -∗
    OwnAbsEntryNested (GF := GF) γt E L S S_sym ρ ctx q_req₁ f_out₁ A₁ [] [] [] [] -∗
    OwnAbsEntryNested γt E L S S_sym ρ' (rbFreshCtx ctx A.absId)
      (FracMap.add (fun ℓ => optQpSub (q_req₀ ℓ) (c ℓ)) q_req₁)
      (FracMap.add f_out₀ keep₁) A [] [] [] [] := by
  intro back ρ' c keep₁
  let ctx' := rbFreshCtx ctx A.absId
  have hwaits_A : A.waitsOn = [] := MergeAbs.waitsOn_nil_lift hm hwaits₀ hwaits₁
  have hnop_A : ∀ p ∈ A.projs, p.isPending = Bool.false := MergeAbs.noPendingProjs_lift hm hnop₀ hnop₁
  have hnop_l₀ : ∀ p ∈ A₀.projs, p.isPendingProjLoans = Bool.false := fun p hp => by
    have h := hnop₀ p hp; cases p <;> simp [AbsProj.isPending, AbsProj.isPendingProjLoans] at h ⊢
  have hnop_l₁ : ∀ p ∈ A₁.projs, p.isPendingProjLoans = Bool.false := fun p hp => by
    have h := hnop₁ p hp; cases p <;> simp [AbsProj.isPending, AbsProj.isPendingProjLoans] at h ⊢
  have hnop_bA : ∀ p ∈ A.projs, p.isPendingProjBorrows = Bool.false := fun p hp => by
    have h := hnop_A p hp; cases p <;> simp [AbsProj.isPending, AbsProj.isPendingProjBorrows] at h ⊢
  have ⟨hallIn₀, hallOut₀⟩ := allInSlotData_eq_of_noTail_lift4 ctx.edgeChildTys hwaits₀ hnop₀
  have ⟨hallIn₁, hallOut₁⟩ := allInSlotData_eq_of_noTail_lift4 ctx.edgeChildTys hwaits₁ hnop₁
  have ⟨hallInA, hallOutA⟩ := allInSlotData_eq_of_noTail_lift4 ctx'.edgeChildTys hwaits_A hnop_A
  obtain ⟨canc, lm₀_rem, bm₁_rem, hp_lm0, hp_lmA, hp_bm1, hp_bmA, hcb₁, hcb₂, _, hcs₄⟩ :=
    MergeAbs.slot_decomp_lift hm
  obtain ⟨htop₁, htop₂, _⟩ := MergeAbs.topBorrowShrRes_decomp_lift hm
  obtain ⟨U_in₀_shr, U_out₁_shr, hshr_1, hshr_2, hshr_3⟩ :=
    absProjShr_merge_step (GF := GF) (γt := γt) (S_sym := S_sym) hm
  obtain ⟨U_in0_mut, U_out1_mut, hmut_1, hmut_2, hmut_3⟩ :=
    absProjMut_merge_step (GF := GF) (γt := γt) (S_sym := S_sym) hm hnoUncancProj
      hdisjProjBorrows huniqProjCancel hnd_in0 hnd_in1 hnd_out0 hnd_out1 hdisj_inProj
  have hnd_lm_c0 : ((canc ++ lm₀_rem).map Prod.fst).Nodup := (hp_lm0.map Prod.fst).nodup_iff.mp hnd_lm₀
  have hnd_lm_A : ((regionAbsLoanMutTys A).map Prod.fst).Nodup := by
    rw [(hp_lmA.map Prod.fst).nodup_iff, List.map_append, List.nodup_append]
    have hnd_lr : (lm₀_rem.map Prod.fst).Nodup := by
      rw [List.map_append, List.nodup_append] at hnd_lm_c0; exact hnd_lm_c0.2.1
    refine ⟨hnd_lr, hnd_lm₁, fun a ha b hb heq => ?_⟩
    rcases List.mem_map.mp ha with ⟨p, hp, rfl⟩; rcases List.mem_map.mp hb with ⟨q, hq, rfl⟩
    exact absurd heq (hdisj_lm p (hp_lm0.symm.subset (List.mem_append_right _ hp)) q hq)
  have hnd_bm_c1 : ((canc ++ bm₁_rem).map Prod.fst).Nodup := (hp_bm1.map Prod.fst).nodup_iff.mp hnd_bm₁
  have hnd_bm_A : ((regionAbsBorrowMutTys A).map Prod.fst).Nodup := by
    rw [(hp_bmA.map Prod.fst).nodup_iff, List.map_append, List.nodup_append]
    have hnd_br : (bm₁_rem.map Prod.fst).Nodup := by
      rw [List.map_append, List.nodup_append] at hnd_bm_c1; exact hnd_bm_c1.2.1
    refine ⟨hnd_bm₀, hnd_br, fun a ha b hb heq => ?_⟩
    rcases List.mem_map.mp ha with ⟨p, hp, rfl⟩; rcases List.mem_map.mp hb with ⟨q, hq, rfl⟩
    exact absurd heq (hdisj_bm p hp q (hp_bm1.symm.subset (List.mem_append_right _ hq)))
  have hnumIn_eq : ∀ B : RegionAbs, B.numInSlots = B.inSlotData.length := fun B => by
    have h1 : B.numLoansMut = B.numLoansMutI := by
      simp [RegionAbs.numLoansMut, RegionAbs.numLoansMutI, RegionAbs.loansMutI, List.length_flatMap]
    rw [RegionAbs.numInSlots_eq, RegionAbs.inSlotData_length, h1]; rfl
  have hnumOut_eq : ∀ B : RegionAbs, B.numOutSlots = B.outSlotData.length := fun B => by
    have h1 : B.numBorrowsMut = B.numBorrowsMutI := by
      simp [RegionAbs.numBorrowsMut, RegionAbs.numBorrowsMutI, RegionAbs.borrowsMutI, List.length_flatMap]
    rw [RegionAbs.numOutSlots_eq, RegionAbs.outSlotData_length, h1]; rfl
  obtain ⟨his₀, his₁⟩ := hm.isStatic_eq
  dsimp only [OwnAbsEntryNested, InterpAbsNested]
  rw [← his₀, ← his₁]
  cases hsA : A.isStatic <;> simp only [Bool.false_eq_true, ↓reduceIte]
  rotate_left
  · iintro ⟨#Hag₀, %vb₀, %hb₀, %hq₀, %hf₀, %hwf₀, _⟩ ⟨#Hag₁, %vb₁, %hb₁, %hq₁, %hf₁, %hwf₁, _⟩
    isplitl []
    · iapply (TriplesAddrAgree.union (R₁ := NestedShrTriple A₀.vals) (R₂ := NestedShrTriple A₁.vals)
        fun ℓs p ℓ ⟨z, hz, hT⟩ => (MergeAbs.vals_mem_lift hm z hz).imp (fun h => ⟨z, h, hT⟩) (fun h => ⟨z, h, hT⟩))
      iframe Hag₀ Hag₁
    iexists back
    ipureintro
    obtain ⟨hp₀, _, he₀, hn₀, hv₀⟩ := (RegionAbs.staticWF_iff A₀).mp hwf₀
    obtain ⟨hp₁, _, he₁, hn₁, hv₁⟩ := (RegionAbs.staticWF_iff A₁).mp hwf₁
    have hwfA : A.staticWF = Bool.true := by
      refine (RegionAbs.staticWF_iff A).mpr ⟨?_, hwaits_A,
        by simp [hm.edgeOutTys_eq, he₀, he₁], by simp [hm.noPureShr_eq, hn₀, hn₁], fun v hv => ?_⟩
      · exact List.eq_nil_iff_forall_not_mem.mpr fun p hp => by
          rcases MergeAbs.projs_mem_imp_lift hm hp with h0 | h1
          · rw [hp₀] at h0; cases h0
          · rw [hp₁] at h1; cases h1
      · rcases MergeAbs.vals_mem_lift hm v hv with h0 | h1
        · exact hv₀ v h0
        · exact hv₁ v h1
    refine ⟨by simp [ρ', SemEnv.getBack, SemEnv.setBack], fun ℓ => ?_, fun ℓ => ?_,
      hwfA, trivial, trivial, trivial, trivial⟩
    · simp [FracMap.add, hq₀ ℓ, hq₁ ℓ, optQpSub, optQpAdd]
    · dsimp only [FracMap.add, keep₁]; rw [hf₀ ℓ, hf₁ ℓ]; split <;> rfl
  iintro ⟨#Hag₀, %f₀', %raw₀, %tbl₀, %psh₀, %pmh₀, %res₀, ⟨%hf₀_eq, %hq_req₀, _⟩, Hraw₀, Hpsh₀, Hpmh₀, Hres₀, ⟨%hf_out₀, Hboth₀⟩⟩
    ⟨#Hag₁, %f₁', %raw₁, %tbl₁, %psh₁, %pmh₁, %res₁, ⟨%hf₁_eq, %hq_req₁, _⟩, Hraw₁, Hpsh₁, Hpmh₁, Hres₁, ⟨%hf_out₁, Hboth₁⟩⟩
  rw [hget₀] at hf₀_eq; cases hf₀_eq
  rw [hget₁] at hf₁_eq; cases hf₁_eq
  isplitl []
  · iapply (TriplesAddrAgree.union (R₁ := NestedShrTriple A₀.vals) (R₂ := NestedShrTriple A₁.vals)
      fun ℓs p ℓ ⟨z, hz, hT⟩ => (MergeAbs.vals_mem_lift hm z hz).imp (fun h => ⟨z, h, hT⟩) (fun h => ⟨z, h, hT⟩))
    iframe Hag₀ Hag₁
  iexists back, raw₀ ++ raw₁, [], iprop(psh₀ ∗ psh₁), iprop(pmh₀ ∗ pmh₁), iprop(res₀ ∗ res₁)
  isplitl []
  · ipureintro
    refine ⟨by simp [ρ', SemEnv.getBack, SemEnv.setBack], fun ℓ hs => ?_,
      (fun _ h => by cases h), (fun _ h => by cases h)⟩
    apply hcs₄ ℓ
    rw [FracMap.add_apply, mrg_optQpAdd_isSome, Bool.or_eq_true] at hs
    rcases hs with h | h
    · cases hq : q_req₀ ℓ with
      | none => rw [hq] at h; cases hc : c ℓ <;> simp [hc, optQpSub] at h
      | some _ => simp [hq_req₀ ℓ (by rw [hq]; rfl)]
    · simp [hq_req₁ ℓ h]
  · isplitl [Hraw₀ Hraw₁]; · iapply (rawShrTokBag_append raw₀ raw₁).mpr; iframe Hraw₀ Hraw₁
    isplitl [Hpsh₀ Hpsh₁]; · iframe Hpsh₀ Hpsh₁
    isplitl [Hpmh₀ Hpmh₁]; · iframe Hpmh₀ Hpmh₁
    isplitl [Hres₀ Hres₁]; · iframe Hres₀ Hres₁
    isplitl []
    · ipureintro; intro ℓ
      rw [FracMap.add_apply, mrg_optQpAdd_isSome]
      by_cases hA : A.containsTopBorrowShrRes ℓ = Bool.true
      · have h01 := htop₁ ℓ hA
        simp only [keep₁, hA, ↓reduceIte, hf_out₀ ℓ, hf_out₁ ℓ]; exact h01
      · have h0 : (f_out₀ ℓ).isSome = Bool.false := by
          rw [hf_out₀ ℓ]; cases h0' : A₀.containsTopBorrowShrRes ℓ
          · rfl
          · exact absurd (htop₂ ℓ h0') hA
        have hA' : A.containsTopBorrowShrRes ℓ = Bool.false := Bool.eq_false_iff.mpr hA
        simp only [keep₁, hA', Bool.false_eq_true, ↓reduceIte, h0, Option.isSome_none, Bool.or_false]
    · isplit
      · icases BI.and_elim_l $$ Hboth₀ with Hrel₀
        icases BI.and_elim_l $$ Hboth₁ with Hrel₁
        iintro ⟨%Hp, %hnoPure⟩ %ls_in ⟨%hnd_in, %hcov_in⟩ Hbag Hraw ⟨Hpsh₀, Hpsh₁⟩ Hpsi _ _ _
        have ⟨hnoPure₀, hnoPure₁⟩ : A₀.noPureShr = Bool.false ∧ A₁.noPureShr = Bool.false := by
          have h := MergeAbs.noPureShr_eq_lift4 hm
          rw [hnoPure] at h
          exact Bool.or_eq_false_iff.mp h.symm
        icases (rawShrTokBag_append raw₀ raw₁).mp $$ Hraw with ⟨Hraw₀, Hraw₁⟩
        icases (shrTokBag_add γt L S (fun ℓ => optQpSub (q_req₀ ℓ) (c ℓ)) q_req₁ ls_in).1 $$ Hbag with ⟨Hq₀', Hq₁⟩
        icases hshr_1 $$ Hpsi with ⟨HU_in₀, Hpsi₁⟩
        have hcov₁ : ls_in.Nodup ∧ ∀ ℓ, (q_req₁ ℓ).isSome = Bool.true → ℓ ∈ ls_in :=
          ⟨hnd_in, fun ℓ hs => hcov_in ℓ (by rw [FracMap.add_apply, mrg_optQpAdd_isSome, hs, Bool.or_true])⟩
        ihave Hpend₁ : absPendingProjShrInputs (GF := GF) γt ctx A₁.projs $$ []
        · iapply (absPendingProjShrInputs_emp_of_noPending hnop_l₁); ipureintro; trivial
        ihave Hch₁ : absChildOutShrInputs (GF := GF) ctx A₁.absId A₁.waitsOn $$ []
        · rw [hwaits₁]; dsimp only [absChildOutShrInputs]; ipureintro; trivial
        ihave HexShr₁ : extraShrEval (GF := GF) [] $$ []
        · dsimp only [extraShrEval, List.foldr]; ipureintro; trivial
        imod Hrel₁ $$ %⟨Hp, hnoPure₁⟩ %ls_in %hcov₁ Hq₁ Hraw₁ Hpsh₁ Hpsi₁ Hpend₁ Hch₁ HexShr₁ with
          ⟨%ls_o1, ⟨%hnd_o1, %hcov_o1⟩, Hsh_o1, Hpso₁, _, _, _⟩
        icases hshr_2 $$ [HU_in₀ Hpso₁] with ⟨Hpsi₀, HU_out₁⟩
        · iframe HU_in₀ Hpso₁
        have hsplit₁ : FracMap.add c keep₁ = f_out₁ := by
          funext ℓ; simp only [FracMap.add_apply, c, keep₁]; split <;> simp
        have hsplit_ent : shrTokBag (GF := GF) γt L S f_out₁ ls_o1 ⊢
            shrTokBag γt L S c ls_o1 ∗ shrTokBag γt L S keep₁ ls_o1 := by
          rw [← hsplit₁]; exact (shrTokBag_add γt L S c keep₁ ls_o1).1
        icases hsplit_ent $$ Hsh_o1 with ⟨Hc, Hkeep⟩
        have hcov_c : ∀ ℓ, (c ℓ).isSome = Bool.true → ℓ ∈ ls_o1 := fun ℓ hs => by
          simp only [c] at hs; split at hs
          · simp at hs
          · exact hcov_o1 ℓ hs
        have hcov_q0' : ∀ ℓ, ((fun ℓ => optQpSub (q_req₀ ℓ) (c ℓ)) ℓ).isSome = Bool.true → ℓ ∈ ls_in :=
          fun ℓ hs => hcov_in ℓ (by rw [FracMap.add_apply, mrg_optQpAdd_isSome, hs, Bool.true_or])
        ihave Hm0 : shrTokBag (GF := GF) γt L S (FracMap.add (fun ℓ => optQpSub (q_req₀ ℓ) (c ℓ)) c)
            (mergeLoans_lift ls_in ls_o1) $$ [Hq₀' Hc]
        · iapply (shrTokBag_merge_lift hnd_in hnd_o1 hcov_q0' hcov_c); iframe Hq₀' Hc
        have hle0 : ∀ ℓ, optQpLe (q_req₀ ℓ) (FracMap.add (fun ℓ => optQpSub (q_req₀ ℓ) (c ℓ)) c ℓ) :=
          fun ℓ => by rw [FracMap.add_apply]; exact optQpLe_add_sub_self_lift _ _
        icases (shrTokBag_split_le γt L S hle0 (mergeLoans_lift ls_in ls_o1)).1 $$ Hm0 with ⟨Hq₀, _⟩
        have hcov₀ : (mergeLoans_lift ls_in ls_o1).Nodup ∧
            ∀ ℓ, (q_req₀ ℓ).isSome = Bool.true → ℓ ∈ mergeLoans_lift ls_in ls_o1 := by
          refine ⟨mergeLoans_nodup_lift hnd_in, fun ℓ hs => ?_⟩
          have h := optQpLe_isSome (hle0 ℓ) hs
          rw [FracMap.add_apply, mrg_optQpAdd_isSome, Bool.or_eq_true] at h
          rcases h with h | h
          · exact mem_mergeLoans_lift.mpr (.inl (hcov_q0' ℓ h))
          · exact mem_mergeLoans_lift.mpr (.inr (hcov_c ℓ h))
        ihave Hpend₀ : absPendingProjShrInputs (GF := GF) γt ctx A₀.projs $$ []
        · iapply (absPendingProjShrInputs_emp_of_noPending hnop_l₀); ipureintro; trivial
        ihave Hch₀ : absChildOutShrInputs (GF := GF) ctx A₀.absId A₀.waitsOn $$ []
        · rw [hwaits₀]; dsimp only [absChildOutShrInputs]; ipureintro; trivial
        ihave HexShr₀ : extraShrEval (GF := GF) [] $$ []
        · dsimp only [extraShrEval, List.foldr]; ipureintro; trivial
        imod Hrel₀ $$ %⟨Hp, hnoPure₀⟩ %(mergeLoans_lift ls_in ls_o1) %hcov₀ Hq₀ Hraw₀ Hpsh₀ Hpsi₀ Hpend₀ Hch₀ HexShr₀ with
          ⟨%ls_o0, ⟨%hnd_o0, %hcov_o0⟩, Hsh_o0, Hpso₀, _, _, _⟩
        have hcov_keep : ∀ ℓ, (keep₁ ℓ).isSome = Bool.true → ℓ ∈ ls_o1 := fun ℓ hs => by
          simp only [keep₁] at hs; split at hs
          · exact hcov_o1 ℓ hs
          · simp at hs
        imodintro
        iexists mergeLoans_lift ls_o0 ls_o1
        isplitl []
        · ipureintro
          refine ⟨mergeLoans_nodup_lift hnd_o0, fun ℓ hs => ?_⟩
          rw [FracMap.add_apply, mrg_optQpAdd_isSome, Bool.or_eq_true] at hs
          rcases hs with h | h
          · exact mem_mergeLoans_lift.mpr (.inl (hcov_o0 ℓ h))
          · exact mem_mergeLoans_lift.mpr (.inr (hcov_keep ℓ h))
        · isplitl [Hsh_o0 Hkeep]
          · iapply (shrTokBag_merge_lift hnd_o0 hnd_o1 hcov_o0 hcov_keep); iframe Hsh_o0 Hkeep
          · isplitl [Hpso₀ HU_out₁]
            · iapply hshr_3; iframe Hpso₀ HU_out₁
            · isplitl []
              · iapply (absPendingProjShrOutputs_emp_of_noPending hnop_bA); ipureintro; trivial
              · isplitl []
                · simp only [beq_self_eq_true, ↓reduceIte, absChildOutShrOutputs]; ipureintro; trivial
                · dsimp only [extraShrEval, List.foldr]; ipureintro; trivial
      · icases BI.and_elim_r $$ Hboth₀ with Hfun₀
        icases BI.and_elim_r $$ Hboth₁ with Hfun₁
        iintro %inHVs %nestedIns %Φ_panic %Ψ %ls_in ⟨%hlen_in_all, %hnd_in, %hcov_in⟩
          Hwp Hmut Hpmut _ _ _ ⟨Hpm₀, Hpm₁⟩ ⟨Hres₀, Hres₁⟩ _ _ Hbag Hraw ⟨Hpsh₀, Hpsh₁⟩ Hpsi
        have hlen_in : inHVs.length = A.numInSlots := by
          rw [hallInA] at hlen_in_all; rw [hlen_in_all, hnumIn_eq A]
        have hlen_lA : (inHVs.take A.numLoansMut).length = (regionAbsLoanMutTys A).length := by
          rw [List.length_take, regionAbsLoanMutTys_length]
          rw [RegionAbs.numInSlots_eq] at hlen_in
          dsimp only [RegionAbs.numLoansMut, RegionAbs.projLoansData] at hlen_in ⊢; omega
        let inTable := A.inSlotData.zip inHVs
        let inTable_mut := A.loansMutData.zip (inHVs.take A.numLoansMut)
        let hvs_lm0 := lm₀_rem.map (fun p => lookupLoanDataVal inTable_mut (toTypedSlot_lift p))
        let argsFor₁_vals := A₁.inSlotData.map (lookupSlotDataVal inTable)
        let argsFor₁_mut := A₁.loansMutData.map (lookupLoanDataVal inTable_mut)
        have hlen_a1 : argsFor₁_vals.length = A₁.numInSlots := by
          dsimp only [argsFor₁_vals, RegionAbs.inSlotData]
          rw [List.length_map, List.length_append, List.length_map, A₁.loansMutData_length,
            RegionAbs.numInSlots_eq]
          dsimp only [RegionAbs.numLoansMut, RegionAbs.projLoansData]
        have hlen_a1_all : argsFor₁_vals.length = (A₁.allInSlotData ctx.edgeChildTys).length := by
          rw [hallIn₁, ← hnumIn_eq A₁]; exact hlen_a1
        have hargs1_take : argsFor₁_vals.take A₁.numLoansMut = argsFor₁_mut := by
          dsimp only [argsFor₁_vals, argsFor₁_mut, RegionAbs.inSlotData]
          rw [List.map_append, List.take_left' (by
            rw [List.length_map, List.length_map, A₁.loansMutData_length]),
            List.map_map]
          exact List.map_congr_left fun p _ => mergeAbs_inSlotData_loans_eq hlen_in p.1 p.2
        let Ψ₁ : List DataVal → IProp GF := fun outVals₁ =>
          LeanDev.ITree.Iris.wpMWithFail (E := Eff) E Φ_panic
            (LeanDev.ITree.ITree.bind
              (f₀ (A₀.inSlotData.map (lookupSlotDataVal
                (cancelProjOutTable A₀ A₁ (A₁.outSlotData.zip outVals₁) ++ A₁.outSlotData.zip outVals₁ ++ inTable))))
              fun outVals₀ =>
                LeanDev.ITree.ITree.ret (A.outSlotData.map
                  (lookupSlotDataVal (A₀.outSlotData.zip outVals₀ ++ A₁.outSlotData.zip outVals₁))))
            Ψ
        irevert Hwp
        dsimp only [LeanDev.ITree.Iris.wpMWithFail, back]
        rw [LeanDev.ITree.Iris.wpWithFail_bind_eq]
        iintro Hwp₁
        icases (rawShrTokBag_append raw₀ raw₁).mp $$ Hraw with ⟨Hraw₀, Hraw₁⟩
        icases (shrTokBag_add γt L S (fun ℓ => optQpSub (q_req₀ ℓ) (c ℓ)) q_req₁ ls_in).1 $$ Hbag with ⟨Hq₀', Hq₁⟩
        icases hshr_1 $$ Hpsi with ⟨HU_in₀, Hpsi₁⟩
        have htake_pmut : (inHVs.drop A.numLoansMut).take A.projLoansData.length = inHVs.drop A.numLoansMut :=
          List.take_of_length_le (by
            rw [List.length_drop, hlen_in, RegionAbs.numInSlots_eq]
            dsimp only [RegionAbs.numLoansMut, RegionAbs.projLoansData]; omega)
        irevert Hpmut; rw [htake_pmut]; iintro Hpmut
        icases (hmut_1 inHVs hlen_in) $$ Hpmut with ⟨HU_in0_mut, Hpmut1⟩
        have hlm_A_eq : inHVs.take A.numLoansMut = (regionAbsLoanMutTys A).map (fun p =>
            lookupLoanDataVal inTable_mut (toTypedSlot_lift p)) := by
          dsimp only [inTable_mut]; rw [mrg_loansMutData_eq_map_lift]
          exact list_map_lookupLoanDataVal_eq_lift4 (regionAbsLoanMutTys A) (inHVs.take A.numLoansMut) hnd_lm_A hlen_lA
        have har_eq : argsFor₁_mut = (regionAbsLoanMutTys A₁).map (fun p =>
            lookupLoanDataVal ((regionAbsLoanMutTys A).map toTypedSlot_lift |>.zip (inHVs.take A.numLoansMut)) (toTypedSlot_lift p)) := by
          simp [argsFor₁_mut, mrg_loansMutData_eq_map_lift, inTable_mut, List.map_map, Function.comp_def]
        have hhl_eq : hvs_lm0 = lm₀_rem.map (fun p =>
            lookupLoanDataVal ((regionAbsLoanMutTys A).map toTypedSlot_lift |>.zip (inHVs.take A.numLoansMut)) (toTypedSlot_lift p)) := by
          simp [hvs_lm0, mrg_loansMutData_eq_map_lift, inTable_mut]
        icases (absMutLoanInputsNested_perm_lift4 (ctx := ctx) hp_lmA hlen_lA) $$ Hmut with
          ⟨%hvs_lm, %ns_lm, ⟨%hlen_lm, %hp_zip_lm⟩, Hmut_perm, Hres_lm_back⟩
        have hvs_lm_eq : hvs_lm = hvs_lm0 ++ argsFor₁_mut := by
          rw [hhl_eq, har_eq, ← List.map_append]
          refine list_map_of_zip_perm_lift4 (xs := regionAbsLoanMutTys A) hlen_lm ?_
          have hlm_A_eq' := hlm_A_eq
          dsimp only [inTable_mut] at hlm_A_eq'
          rw [mrg_loansMutData_eq_map_lift] at hlm_A_eq'
          rw [← hlm_A_eq']; exact hp_zip_lm
        have hlen_lm0 : hvs_lm0.length = lm₀_rem.length := List.length_map _
        irevert Hmut_perm; rw [hvs_lm_eq]; iintro Hmut_perm
        icases (absMutLoanInputsNested_append_elim_lift4 (ctx := ctx) hlen_lm0) $$ Hmut_perm with
          ⟨%ns_lm0, %ns_lm1, Hlm0, Hlm1, Hres_lm_app⟩
        ihave Hlm1' : absMutLoanInputsNested (GF := GF) γt L (regionAbsLoanMutTys A₁)
            (argsFor₁_vals.take A₁.numLoansMut) ns_lm1 $$ [Hlm1]
        · rw [hargs1_take]; iexact Hlm1
        have hcov₁ : ls_in.Nodup ∧ ∀ ℓ, (q_req₁ ℓ).isSome = Bool.true → ℓ ∈ ls_in :=
          ⟨hnd_in, fun ℓ hs => hcov_in ℓ (by rw [FracMap.add_apply, mrg_optQpAdd_isSome, hs, Bool.or_true])⟩
        have htake_pmut1 : (argsFor₁_vals.drop A₁.numLoansMut).take A₁.projLoansData.length =
            argsFor₁_vals.drop A₁.numLoansMut :=
          List.take_of_length_le (by
            rw [List.length_drop, hlen_a1, RegionAbs.numInSlots_eq]
            dsimp only [RegionAbs.numLoansMut, RegionAbs.projLoansData]; omega)
        have htake_pmut1' := htake_pmut1
        dsimp only [argsFor₁_vals, inTable] at htake_pmut1'
        irevert Hpmut1; rw [← htake_pmut1']; iintro Hpmut1
        ihave Hpend₁ : absPendingProjInputs (GF := GF) γt ctx A₁.projs ((argsFor₁_vals.drop A₁.numInSlots).take A₁.pendingProjLoansData.length) $$ []
        · have hdrop1 : (argsFor₁_vals.drop A₁.numInSlots).take A₁.pendingProjLoansData.length = [] := by
            rw [List.drop_of_length_le (Nat.le_of_eq hlen_a1), List.take_nil]
          rw [hdrop1]; iapply (absPendingProjInputs_emp_of_noPending hnop_l₁); ipureintro; trivial
        ihave Hch₁ : absChildOutInputs (GF := GF) ctx A₁.absId A₁.waitsOn (argsFor₁_vals.drop (A₁.numInSlots + A₁.pendingProjLoansData.length)) $$ []
        · have hdrop1_ch : argsFor₁_vals.drop (A₁.numInSlots + A₁.pendingProjLoansData.length) = [] :=
            List.drop_of_length_le (by rw [hlen_a1]; omega)
          rw [hwaits₁, hdrop1_ch]; dsimp only [absChildOutInputs]; ipureintro; trivial
        ihave HchShr₁ : absChildOutShrInputs (GF := GF) ctx A₁.absId A₁.waitsOn $$ []
        · rw [hwaits₁]; dsimp only [absChildOutShrInputs]; ipureintro; trivial
        ihave HexIn₁ : extraInsEval (GF := GF) ctx A₁.absId [] (tbl₁ ++ (A₁.allInSlotData ctx.edgeChildTys).zip argsFor₁_vals) $$ []
        · rw [extraInsEval_nil]; ipureintro; trivial
        ihave HexShrIn₁ : extraShrEval (GF := GF) [] $$ []
        · dsimp only [extraShrEval, List.foldr]; ipureintro; trivial
        imod Hfun₁ $$ %argsFor₁_vals %ns_lm1 %Φ_panic %Ψ₁ %ls_in %⟨hlen_a1_all, hcov₁⟩
            Hwp₁ Hlm1' Hpmut1 Hpend₁ Hch₁ HchShr₁ Hpm₁ Hres₁ HexIn₁ HexShrIn₁ Hq₁ Hraw₁ Hpsh₁ Hpsi₁ with
          ⟨%outHVs₁, %ls_o1, ⟨%hlen_o1_all, %hnd_o1, %hcov_o1⟩, HΨ₁, Hbm1_all, Hpout1, _, HresLoan₁, _, _, Hsh_o1, Hpso1, _, _⟩
        have hlen_o1 : outHVs₁.length = A₁.numOutSlots := by
          rw [hallOut₁, hctx₁, List.length_nil, Nat.add_zero] at hlen_o1_all
          rw [hlen_o1_all, hnumOut_eq A₁]
        have htake_all1 : outHVs₁.take A₁.allOutSlotData.length = outHVs₁ :=
          List.take_of_length_le (by rw [hallOut₁, ← hnumOut_eq A₁, hlen_o1]; exact Nat.le_refl _)
        have htake_nout1 : outHVs₁.take A₁.numOutSlots = outHVs₁ :=
          List.take_of_length_le (Nat.le_of_eq hlen_o1)
        icases hshr_2 $$ [HU_in₀ Hpso1] with ⟨Hpsi₀, HU_out₁⟩
        · iframe HU_in₀ Hpso1
        irevert Hpout1; rw [htake_all1, htake_nout1]; iintro Hpout1
        icases (hmut_2 inHVs outHVs₁ hlen_in hlen_o1) $$ [HU_in0_mut Hpout1] with ⟨Hpmut0, HU_out1_mut⟩
        · iframe HU_in0_mut Hpout1
        let outTable₁ := A₁.outSlotData.zip outHVs₁
        let outTable₁_mut := A₁.borrowsMutData.zip (outHVs₁.take A₁.numBorrowsMut)
        let hvs_canc := canc.map (fun p => lookupLoanDataVal outTable₁_mut (toTypedSlot_lift p))
        let hvs_bm1 := bm₁_rem.map (fun p => lookupLoanDataVal outTable₁_mut (toTypedSlot_lift p))
        let argsFor₀_vals := A₀.inSlotData.map
          (lookupSlotDataVal (cancelProjOutTable A₀ A₁ outTable₁ ++ outTable₁ ++ inTable))
        let argsFor₀_mut := A₀.loansMutData.map (lookupLoanDataVal (outTable₁_mut ++ inTable_mut))
        have hlen_a0 : argsFor₀_vals.length = A₀.numInSlots := by
          dsimp only [argsFor₀_vals, RegionAbs.inSlotData]
          rw [List.length_map, List.length_append, List.length_map, A₀.loansMutData_length,
            RegionAbs.numInSlots_eq]
          dsimp only [RegionAbs.numLoansMut, RegionAbs.projLoansData]
        have hlen_a0_all : argsFor₀_vals.length = (A₀.allInSlotData ctx.edgeChildTys).length := by
          rw [hallIn₀, ← hnumIn_eq A₀]; exact hlen_a0
        have hargs0_take : argsFor₀_vals.take A₀.numLoansMut = argsFor₀_mut := by
          dsimp only [argsFor₀_vals, argsFor₀_mut, RegionAbs.inSlotData]
          rw [List.map_append, List.take_left' (by
            rw [List.length_map, List.length_map, A₀.loansMutData_length]),
            List.map_map]
          exact List.map_congr_left fun p _ => mergeAbs_lookup_loan_cancelProj hlen_in hlen_o1 p.1 p.2
        let Ψ₀ : List DataVal → IProp GF := fun outVals₀ =>
          LeanDev.ITree.Iris.wpMWithFail (E := Eff) E Φ_panic
            (LeanDev.ITree.ITree.ret (A.outSlotData.map
              (lookupSlotDataVal (A₀.outSlotData.zip outVals₀ ++ outTable₁))))
            Ψ
        irevert HΨ₁
        dsimp only [Ψ₁, LeanDev.ITree.Iris.wpMWithFail]
        rw [LeanDev.ITree.Iris.wpWithFail_bind_eq]
        iintro Hwp₀
        have hsplit₁ : FracMap.add c keep₁ = f_out₁ := by
          funext ℓ; simp only [FracMap.add_apply, c, keep₁]; split <;> simp
        have hsplit_ent : shrTokBag (GF := GF) γt L S f_out₁ ls_o1 ⊢
            shrTokBag γt L S c ls_o1 ∗ shrTokBag γt L S keep₁ ls_o1 := by
          rw [← hsplit₁]; exact (shrTokBag_add γt L S c keep₁ ls_o1).1
        icases hsplit_ent $$ Hsh_o1 with ⟨Hc, Hkeep⟩
        have hlen_b1 : (outHVs₁.take A₁.numBorrowsMut).length = (regionAbsBorrowMutTys A₁).length := by
          rw [List.length_take, regionAbsBorrowMutTys_length]
          rw [RegionAbs.numOutSlots_eq] at hlen_o1
          dsimp only [RegionAbs.numBorrowsMut, RegionAbs.projBorrowsData] at hlen_o1 ⊢; omega
        have hbm1_eq : (outHVs₁.take A₁.numBorrowsMut) = (regionAbsBorrowMutTys A₁).map (fun p =>
            lookupLoanDataVal outTable₁_mut (toTypedSlot_lift p)) := by
          dsimp only [outTable₁_mut]; rw [mrg_borrowsMutData_eq_map_lift]
          exact list_map_lookupLoanDataVal_eq_lift4 (regionAbsBorrowMutTys A₁) (outHVs₁.take A₁.numBorrowsMut) hnd_bm₁ hlen_b1
        have hlen_canc : hvs_canc.length = canc.length := List.length_map _
        ihave Hbm1_sl : listZipSep_lift4 (mutBorrowAtom_lift4 γt L ctx)
            (regionAbsBorrowMutTys A₁) (outHVs₁.take A₁.numBorrowsMut) $$ [Hbm1_all]
        · irevert Hbm1_all; rw [absMutBorrowOutputsNested_eq_listZipSep_lift4 hlen_b1]
          iintro H; iexact H
        ihave Hbm1_sp : listZipSep_lift4 (mutBorrowAtom_lift4 γt L ctx)
            (canc ++ bm₁_rem) (hvs_canc ++ hvs_bm1) $$ [Hbm1_sl]
        · irevert Hbm1_sl; rw [hbm1_eq]
          have hcb_eq : hvs_canc ++ hvs_bm1 = (canc ++ bm₁_rem).map
              (fun p => lookupLoanDataVal outTable₁_mut (toTypedSlot_lift p)) := (List.map_append).symm
          rw [hcb_eq]
          iintro Hbm1_sl
          iapply (listZipSep_map_perm_lift4 (mutBorrowAtom_lift4 γt L ctx)
            (fun p => lookupLoanDataVal outTable₁_mut (toTypedSlot_lift p)) hp_bm1)
          iexact Hbm1_sl
        icases (listZipSep_append_lift4 (mutBorrowAtom_lift4 γt L ctx) hlen_canc).1 $$ Hbm1_sp with
          ⟨Hcanc_kp, Hbm1⟩
        icases (mutBorrow_canc_to_loanInputs_lift4 hlen_canc) $$ Hcanc_kp with ⟨%ns_canc, Hmut_canc⟩
        have hargs0_eq : argsFor₀_mut = (regionAbsLoanMutTys A₀).map (fun p =>
            lookupLoanDataVal (((canc ++ lm₀_rem).map toTypedSlot_lift).zip (hvs_canc ++ hvs_lm0)) (toTypedSlot_lift p)) := by
          simp only [argsFor₀_mut, mrg_loansMutData_eq_map_lift, List.map_map, Function.comp_def]
          refine List.map_congr_left fun p hp => ?_
          have hnd_canc : (canc.map Prod.fst).Nodup := by
            rw [List.map_append, List.nodup_append] at hnd_lm_c0; exact hnd_lm_c0.1
          have hnd_lr' : (lm₀_rem.map Prod.fst).Nodup := by
            rw [List.map_append, List.nodup_append] at hnd_lm_c0; exact hnd_lm_c0.2.1
          have hp_c0 := hp_lm0.subset hp
          rcases List.mem_append.mp hp_c0 with hpc | hpl
          · rw [mrg_lookupLoanDataVal_append_left_lift hlen_canc hpc]
            have hmem_o1 : toTypedSlot_lift p ∈ outTable₁_mut.map Prod.fst := by
              rw [List.map_fst_zip (Nat.le_of_eq (by rw [mrg_borrowsMutData_length_lift]; exact (hlen_b1.trans (regionAbsBorrowMutTys_length A₁)).symm)),
                mrg_borrowsMutData_eq_map_lift]
              exact List.mem_map_of_mem (hp_bm1.symm.subset (List.mem_append_left _ hpc))
            rw [lookupLoanDataVal_append_of_mem_lift hmem_o1]
            dsimp only [hvs_canc]
            exact (mrg_lookupLoanDataVal_zip_map_lift canc (fun q => lookupLoanDataVal outTable₁_mut q) hnd_canc hpc).symm
          · have hnot_c : p.1 ∉ canc.map Prod.fst := fun hm => by
              rw [List.map_append, List.nodup_append] at hnd_lm_c0
              exact hnd_lm_c0.2.2 p.1 hm p.1 (List.mem_map_of_mem hpl) rfl
            have hnot_b1 : p.1 ∉ (regionAbsBorrowMutTys A₁).map Prod.fst := fun hm => by
              rcases List.mem_map.mp hm with ⟨q, hq, hqp⟩
              have hcA := mem_regionAbsLoanMutTys_containsLoanMut_lift (A := A) (hp_lmA.symm.subset (List.mem_append_left _ hpl))
              have hc0 := mem_regionAbsLoanMutTys_containsLoanMut_lift hp
              have hc1 := mem_regionAbsBorrowMutTys_containsBorrowMut_lift hq
              rw [hqp] at hc1
              rw [hnoUncanc p.1 hc0 hc1] at hcA; cases hcA
            have hnot_o1 : (toTypedSlot_lift p).1 ∉ outTable₁_mut.map (fun e => e.1.1) := by
              rw [show outTable₁_mut.map (fun e => e.1.1) = (outTable₁_mut.map Prod.fst).map Prod.fst from (List.map_map).symm,
                List.map_fst_zip (Nat.le_of_eq (by rw [mrg_borrowsMutData_length_lift]; exact (hlen_b1.trans (regionAbsBorrowMutTys_length A₁)).symm)),
                mrg_borrowsMutData_eq_map_lift, List.map_map]
              simpa [toTypedSlot_lift, Function.comp_def] using hnot_b1
            rw [mrg_lookupLoanDataVal_append_right_lift hlen_canc hnot_c, lookupLoanDataVal_append_of_not_mem_lift hnot_o1]
            dsimp only [hvs_lm0]
            exact (mrg_lookupLoanDataVal_zip_map_lift lm₀_rem (fun q => lookupLoanDataVal inTable_mut q) hnd_lr' hpl).symm
        icases (absMutLoanInputsNested_append_intro_lift4 (ctx := ctx) hlen_canc) $$ [Hmut_canc Hlm0] with
          ⟨Hlm0_app, Hres_app0⟩
        · iframe Hmut_canc Hlm0
        have hlen_clm0 : (hvs_canc ++ hvs_lm0).length = (canc ++ lm₀_rem).length := by
          simp [hvs_canc, hvs_lm0]
        icases (absMutLoanInputsNested_perm_lift4 (ctx := ctx) hp_lm0.symm hlen_clm0) $$ Hlm0_app with
          ⟨%hvs_0, %ns₀, ⟨%hlen_0, %hp_zip_0⟩, Hlm0_perm, Hres_back0⟩
        have hvs_0_eq : hvs_0 = argsFor₀_mut := by
          rw [hargs0_eq]
          have heq_f : hvs_canc ++ hvs_lm0 = (canc ++ lm₀_rem).map (fun p =>
              lookupLoanDataVal (((canc ++ lm₀_rem).map toTypedSlot_lift).zip (hvs_canc ++ hvs_lm0)) (toTypedSlot_lift p)) :=
            list_map_lookupLoanDataVal_eq_lift4 (canc ++ lm₀_rem) (hvs_canc ++ hvs_lm0)
              hnd_lm_c0 hlen_clm0
          rw [heq_f] at hp_zip_0
          exact list_map_of_zip_perm_lift4 hlen_0 hp_zip_0
        ihave Hlm0_in : absMutLoanInputsNested (GF := GF) γt L (regionAbsLoanMutTys A₀)
            (argsFor₀_vals.take A₀.numLoansMut) ns₀ $$ [Hlm0_perm]
        · rw [hargs0_take, ← hvs_0_eq]; iexact Hlm0_perm
        have hcov_c : ∀ ℓ, (c ℓ).isSome = Bool.true → ℓ ∈ ls_o1 := fun ℓ hs => by
          simp only [c] at hs; split at hs
          · simp at hs
          · exact hcov_o1 ℓ hs
        have hcov_q0' : ∀ ℓ, ((fun ℓ => optQpSub (q_req₀ ℓ) (c ℓ)) ℓ).isSome = Bool.true → ℓ ∈ ls_in :=
          fun ℓ hs => hcov_in ℓ (by rw [FracMap.add_apply, mrg_optQpAdd_isSome, hs, Bool.true_or])
        ihave Hm0 : shrTokBag (GF := GF) γt L S (FracMap.add (fun ℓ => optQpSub (q_req₀ ℓ) (c ℓ)) c)
            (mergeLoans_lift ls_in ls_o1) $$ [Hq₀' Hc]
        · iapply (shrTokBag_merge_lift hnd_in hnd_o1 hcov_q0' hcov_c); iframe Hq₀' Hc
        have hle0 : ∀ ℓ, optQpLe (q_req₀ ℓ) (FracMap.add (fun ℓ => optQpSub (q_req₀ ℓ) (c ℓ)) c ℓ) :=
          fun ℓ => by rw [FracMap.add_apply]; exact optQpLe_add_sub_self_lift _ _
        icases (shrTokBag_split_le γt L S hle0 (mergeLoans_lift ls_in ls_o1)).1 $$ Hm0 with ⟨Hq₀, _⟩
        have hcov₀ : (mergeLoans_lift ls_in ls_o1).Nodup ∧
            ∀ ℓ, (q_req₀ ℓ).isSome = Bool.true → ℓ ∈ mergeLoans_lift ls_in ls_o1 := by
          refine ⟨mergeLoans_nodup_lift hnd_in, fun ℓ hs => ?_⟩
          have h := optQpLe_isSome (hle0 ℓ) hs
          rw [FracMap.add_apply, mrg_optQpAdd_isSome, Bool.or_eq_true] at h
          rcases h with h | h
          · exact mem_mergeLoans_lift.mpr (.inl (hcov_q0' ℓ h))
          · exact mem_mergeLoans_lift.mpr (.inr (hcov_c ℓ h))
        have htake_pmut0 : (argsFor₀_vals.drop A₀.numLoansMut).take A₀.projLoansData.length =
            argsFor₀_vals.drop A₀.numLoansMut :=
          List.take_of_length_le (by
            rw [List.length_drop, hlen_a0, RegionAbs.numInSlots_eq]
            dsimp only [RegionAbs.numLoansMut, RegionAbs.projLoansData]; omega)
        have htake_pmut0' := htake_pmut0
        dsimp only [argsFor₀_vals, outTable₁, inTable] at htake_pmut0'
        irevert Hpmut0; rw [← htake_pmut0']; iintro Hpmut0
        ihave Hpend₀ : absPendingProjInputs (GF := GF) γt ctx A₀.projs ((argsFor₀_vals.drop A₀.numInSlots).take A₀.pendingProjLoansData.length) $$ []
        · have hdrop0 : (argsFor₀_vals.drop A₀.numInSlots).take A₀.pendingProjLoansData.length = [] := by
            rw [List.drop_of_length_le (Nat.le_of_eq hlen_a0), List.take_nil]
          rw [hdrop0]; iapply (absPendingProjInputs_emp_of_noPending hnop_l₀); ipureintro; trivial
        ihave Hch₀ : absChildOutInputs (GF := GF) ctx A₀.absId A₀.waitsOn (argsFor₀_vals.drop (A₀.numInSlots + A₀.pendingProjLoansData.length)) $$ []
        · have hdrop0_ch : argsFor₀_vals.drop (A₀.numInSlots + A₀.pendingProjLoansData.length) = [] :=
            List.drop_of_length_le (by rw [hlen_a0]; omega)
          rw [hwaits₀, hdrop0_ch]; dsimp only [absChildOutInputs]; ipureintro; trivial
        ihave HchShr₀ : absChildOutShrInputs (GF := GF) ctx A₀.absId A₀.waitsOn $$ []
        · rw [hwaits₀]; dsimp only [absChildOutShrInputs]; ipureintro; trivial
        ihave HexIn₀ : extraInsEval (GF := GF) ctx A₀.absId [] (tbl₀ ++ (A₀.allInSlotData ctx.edgeChildTys).zip argsFor₀_vals) $$ []
        · rw [extraInsEval_nil]; ipureintro; trivial
        ihave HexShrIn₀ : extraShrEval (GF := GF) [] $$ []
        · dsimp only [extraShrEval, List.foldr]; ipureintro; trivial
        imod Hfun₀ $$ %argsFor₀_vals %ns₀ %Φ_panic %Ψ₀ %(mergeLoans_lift ls_in ls_o1) %⟨hlen_a0_all, hcov₀⟩
            Hwp₀ Hlm0_in Hpmut0 Hpend₀ Hch₀ HchShr₀ Hpm₀ Hres₀ HexIn₀ HexShrIn₀ Hq₀ Hraw₀ Hpsh₀ Hpsi₀ with
          ⟨%outHVs₀, %ls_o0, ⟨%hlen_o0_all, %hnd_o0, %hcov_o0⟩, HΨ₀, Hbm0, Hpout0, _, HresLoan₀, _, _, Hsh_o0, Hpso0, _, _⟩
        have hlen_o0 : outHVs₀.length = A₀.numOutSlots := by
          rw [hallOut₀, hctx₀, List.length_nil, Nat.add_zero] at hlen_o0_all
          rw [hlen_o0_all, hnumOut_eq A₀]
        have htake_all0 : outHVs₀.take A₀.allOutSlotData.length = outHVs₀ :=
          List.take_of_length_le (by rw [hallOut₀, ← hnumOut_eq A₀, hlen_o0]; exact Nat.le_refl _)
        have htake_nout0 : outHVs₀.take A₀.numOutSlots = outHVs₀ :=
          List.take_of_length_le (Nat.le_of_eq hlen_o0)
        irevert HΨ₀
        dsimp only [Ψ₀, LeanDev.ITree.Iris.wpMWithFail]
        rw [LeanDev.ITree.Iris.wpWithFail_ret]
        iintro HΨ_fupd
        imod HΨ_fupd with HΨ
        let outTable₀ := A₀.outSlotData.zip outHVs₀
        let outTable₀_mut := A₀.borrowsMutData.zip (outHVs₀.take A₀.numBorrowsMut)
        let mergedOut_vals := A.outSlotData.map (lookupSlotDataVal (outTable₀ ++ outTable₁))
        let mergedOut_mut := A.borrowsMutData.map (lookupLoanDataVal (outTable₀_mut ++ outTable₁_mut))
        have hlen_mout : mergedOut_vals.length = A.numOutSlots := by
          dsimp only [mergedOut_vals, RegionAbs.outSlotData]
          rw [List.length_map, List.length_append, List.length_map, A.borrowsMutData_length,
            RegionAbs.numOutSlots_eq]
          dsimp only [RegionAbs.numBorrowsMut, RegionAbs.projBorrowsData]
        have hlen_mout_all : mergedOut_vals.length = A.allOutSlotData.length + (ctx'.childTys A.absId).length := by
          have hch_nil : ctx'.childTys A.absId = [] := by simp [ctx', NestedResCtx.childTys]
          rw [hallOutA, hch_nil, List.length_nil, Nat.add_zero, ← hnumOut_eq A]; exact hlen_mout
        have htake_allA : mergedOut_vals.take A.allOutSlotData.length = mergedOut_vals :=
          List.take_of_length_le (by rw [hallOutA, ← hnumOut_eq A, hlen_mout]; exact Nat.le_refl _)
        have htake_noutA : mergedOut_vals.take A.numOutSlots = mergedOut_vals :=
          List.take_of_length_le (Nat.le_of_eq hlen_mout)
        have hmout_take : mergedOut_vals.take A.numBorrowsMut = mergedOut_mut := by
          dsimp only [mergedOut_vals, mergedOut_mut, RegionAbs.outSlotData]
          rw [List.map_append, List.take_left' (by
            rw [List.length_map, List.length_map, A.borrowsMutData_length]),
            List.map_map]
          exact List.map_congr_left fun p _ => mergeAbs_lookup_loan_out hlen_o0 hlen_o1 p.1 p.2
        have hlen_b0 : (outHVs₀.take A₀.numBorrowsMut).length = (regionAbsBorrowMutTys A₀).length := by
          rw [List.length_take, regionAbsBorrowMutTys_length]
          rw [RegionAbs.numOutSlots_eq] at hlen_o0
          dsimp only [RegionAbs.numBorrowsMut, RegionAbs.projBorrowsData] at hlen_o0 ⊢; omega
        have hmout_eq : mergedOut_mut = (regionAbsBorrowMutTys A).map (fun p =>
            lookupLoanDataVal (((regionAbsBorrowMutTys A₀ ++ bm₁_rem).map toTypedSlot_lift).zip
              (outHVs₀.take A₀.numBorrowsMut ++ hvs_bm1)) (toTypedSlot_lift p)) := by
          simp only [mergedOut_mut, mrg_borrowsMutData_eq_map_lift, List.map_map, Function.comp_def]
          refine List.map_congr_left fun p hp => ?_
          have hnd_br : (bm₁_rem.map Prod.fst).Nodup := by
            rw [List.map_append, List.nodup_append] at hnd_bm_c1; exact hnd_bm_c1.2.1
          rcases List.mem_append.mp (hp_bmA.subset hp) with hp0 | hp1
          · rw [mrg_lookupLoanDataVal_append_left_lift hlen_b0 hp0]
            have hmem_o0 : toTypedSlot_lift p ∈ outTable₀_mut.map Prod.fst := by
              rw [List.map_fst_zip (Nat.le_of_eq (by rw [mrg_borrowsMutData_length_lift]; exact (hlen_b0.trans (regionAbsBorrowMutTys_length A₀)).symm)),
                mrg_borrowsMutData_eq_map_lift]
              exact List.mem_map_of_mem hp0
            rw [lookupLoanDataVal_append_of_mem_lift hmem_o0]; simp [outTable₀_mut, mrg_borrowsMutData_eq_map_lift]
          · have hnot_b0 : p.1 ∉ (regionAbsBorrowMutTys A₀).map Prod.fst := fun hm => by
              rcases List.mem_map.mp hm with ⟨q, hq, hqp⟩
              exact hdisj_bm q hq p (hp_bm1.symm.subset (List.mem_append_right _ hp1)) hqp
            have hnot_o0 : (toTypedSlot_lift p).1 ∉ outTable₀_mut.map (fun e => e.1.1) := by
              rw [show outTable₀_mut.map (fun e => e.1.1) = (outTable₀_mut.map Prod.fst).map Prod.fst from (List.map_map).symm,
                List.map_fst_zip (Nat.le_of_eq (by rw [mrg_borrowsMutData_length_lift]; exact (hlen_b0.trans (regionAbsBorrowMutTys_length A₀)).symm)),
                mrg_borrowsMutData_eq_map_lift, List.map_map]
              simpa [toTypedSlot_lift, Function.comp_def] using hnot_b0
            rw [mrg_lookupLoanDataVal_append_right_lift hlen_b0 hnot_b0, lookupLoanDataVal_append_of_not_mem_lift hnot_o0]
            dsimp only [hvs_bm1]
            exact (mrg_lookupLoanDataVal_zip_map_lift bm₁_rem (fun q => lookupLoanDataVal outTable₁_mut q) hnd_br hp1).symm
        have hnd_bm_comb : ((regionAbsBorrowMutTys A₀ ++ bm₁_rem).map Prod.fst).Nodup := by
          rw [List.map_append, List.nodup_append]
          have hnd_br : (bm₁_rem.map Prod.fst).Nodup := by
            rw [List.map_append, List.nodup_append] at hnd_bm_c1; exact hnd_bm_c1.2.1
          exact ⟨hnd_bm₀, hnd_br, fun a ha b hb heq => by
            rcases List.mem_map.mp ha with ⟨p, hp, rfl⟩; rcases List.mem_map.mp hb with ⟨q, hq, rfl⟩
            exact hdisj_bm p hp q (hp_bm1.symm.subset (List.mem_append_right _ hq)) heq⟩
        have hlen_mout_bm : (mergedOut_vals.take A.numBorrowsMut).length = (regionAbsBorrowMutTys A).length := by
          rw [hmout_take]; dsimp only [mergedOut_mut]
          rw [List.length_map, A.borrowsMutData_length, regionAbsBorrowMutTys_length]
        have hcov_keep : ∀ ℓ, (keep₁ ℓ).isSome = Bool.true → ℓ ∈ ls_o1 := fun ℓ hs => by
          simp only [keep₁] at hs; split at hs
          · exact hcov_o1 ℓ hs
          · simp at hs
        imodintro
        iexists mergedOut_vals, mergeLoans_lift ls_o0 ls_o1
        isplitl []
        · ipureintro
          refine ⟨hlen_mout_all, mergeLoans_nodup_lift hnd_o0, fun ℓ hs => ?_⟩
          rw [FracMap.add_apply, mrg_optQpAdd_isSome, Bool.or_eq_true] at hs
          rcases hs with h | h
          · exact mem_mergeLoans_lift.mpr (.inl (hcov_o0 ℓ h))
          · exact mem_mergeLoans_lift.mpr (.inr (hcov_keep ℓ h))
        iframe HΨ
        isplitl [Hbm0 Hbm1]
        · ihave Hbm0_sl : listZipSep_lift4 (mutBorrowAtom_lift4 γt L ctx)
              (regionAbsBorrowMutTys A₀) (outHVs₀.take A₀.numBorrowsMut) $$ [Hbm0]
          · irevert Hbm0; rw [htake_all0, absMutBorrowOutputsNested_eq_listZipSep_lift4 hlen_b0]
            iintro H; iexact H
          rw [htake_allA, hmout_take,
            absMutBorrowOutputsNested_eq_listZipSep_lift4 (by rw [← hmout_take]; exact hlen_mout_bm),
            show mutBorrowAtom_lift4 γt L (rbFreshCtx ctx A.absId) =
              mutBorrowAtom_lift4 γt L ctx from rfl,
            hmout_eq]
          iapply (listZipSep_map_perm_lift4 (mutBorrowAtom_lift4 γt L ctx)
            (fun p => lookupLoanDataVal (((regionAbsBorrowMutTys A₀ ++ bm₁_rem).map toTypedSlot_lift).zip
              (outHVs₀.take A₀.numBorrowsMut ++ hvs_bm1)) (toTypedSlot_lift p)) hp_bmA.symm)
          have hlhs_eq : outHVs₀.take A₀.numBorrowsMut ++ hvs_bm1 =
              (regionAbsBorrowMutTys A₀ ++ bm₁_rem).map (fun p =>
                lookupLoanDataVal (((regionAbsBorrowMutTys A₀ ++ bm₁_rem).map toTypedSlot_lift).zip
                  (outHVs₀.take A₀.numBorrowsMut ++ hvs_bm1)) (toTypedSlot_lift p)) :=
            list_map_lookupLoanDataVal_eq_lift4 (regionAbsBorrowMutTys A₀ ++ bm₁_rem)
              (outHVs₀.take A₀.numBorrowsMut ++ hvs_bm1) hnd_bm_comb (by simp [hlen_b0, hvs_bm1])
          rw [← hlhs_eq]
          iapply (listZipSep_append_lift4 (mutBorrowAtom_lift4 γt L ctx) hlen_b0).mpr
          iframe Hbm0_sl Hbm1
        isplitl [Hpout0 HU_out1_mut]
        · rw [htake_allA, htake_noutA]
          dsimp only [mergedOut_vals, RegionAbs.outSlotData]
          rw [List.map_append, List.drop_left' (by
            rw [List.length_map, List.length_map, A.borrowsMutData_length])]
          have hd_eq : A.projBorrowsData.map (lookupSlotDataVal (outTable₀ ++ outTable₁)) =
              ((A.outSlotData.map (lookupSlotDataVal (A₀.outSlotData.zip outHVs₀ ++ A₁.outSlotData.zip outHVs₁))).drop A.numBorrowsMut) := by
            dsimp only [RegionAbs.outSlotData, outTable₀, outTable₁]
            rw [List.map_append, List.drop_left' (by
              rw [List.length_map, List.length_map, A.borrowsMutData_length])]
          rw [hd_eq]
          iapply (hmut_3 outHVs₀ outHVs₁ hlen_o0 hlen_o1)
          irevert Hpout0; rw [htake_all0, htake_nout0]; iintro Hpout0
          iframe Hpout0 HU_out1_mut
        isplitl []
        · have hdrop_pendA : (mergedOut_vals.take A.allOutSlotData.length).drop A.numOutSlots = [] := by
            rw [htake_allA, List.drop_of_length_le (Nat.le_of_eq hlen_mout)]
          rw [hdrop_pendA]; iapply (absPendingProjOutputs_emp_of_noPending hnop_bA); ipureintro; trivial
        isplitl [HresLoan₀ HresLoan₁ Hres_app0 Hres_back0 Hres_lm_app Hres_lm_back]
        · ihave Hres₀' : absNestedLoanResiduals ctx (regionAbsLoanMutTys A₀) hvs_0 ns₀ $$ [HresLoan₀]
          · rw [hvs_0_eq, ← hargs0_take]; iexact HresLoan₀
          icases Hres_back0 $$ Hres₀' with Hres_clm0
          icases Hres_app0 $$ Hres_clm0 with ⟨_, Hres_lm0⟩
          ihave Hres₁' : absNestedLoanResiduals ctx (regionAbsLoanMutTys A₁) argsFor₁_mut ns_lm1 $$ [HresLoan₁]
          · rw [← hargs1_take]; iexact HresLoan₁
          icases Hres_lm_app $$ Hres_lm0 with Hres_lm_app1
          icases Hres_lm_app1 $$ Hres₁' with Hres_step
          have hnlr_eq : ∀ slots hvs ns, absNestedLoanResiduals (rbFreshCtx ctx A.absId) slots hvs ns =
              absNestedLoanResiduals ctx slots hvs ns := fun slots hvs ns => by
            induction slots generalizing hvs ns with
            | nil => cases hvs <;> cases ns <;> rfl
            | cons hd tl ih =>
              cases hvs with | nil => rfl | cons hv hvs' =>
              dsimp only [absNestedLoanResiduals]
              cases isNestedMutSlot hd.2
              · simp only [Bool.false_eq_true, ↓reduceIte]; exact ih hvs' ns
              · cases ns with | nil => rfl | cons _ resRest => simp only [↓reduceIte, ih hvs' resRest]
          rw [hnlr_eq]; iapply Hres_lm_back; iexact Hres_step
        isplitl []
        · have hdrop_A : mergedOut_vals.drop A.allOutSlotData.length = [] :=
            List.drop_of_length_le (by rw [hallOutA, ← hnumOut_eq A, hlen_mout]; exact Nat.le_refl _)
          rw [hdrop_A]; simp only [beq_self_eq_true, ↓reduceIte, absChildOutOutputs]; ipureintro; trivial
        isplitl []
        · simp only [beq_self_eq_true, ↓reduceIte, absChildOutShrOutputs]; ipureintro; trivial
        isplitl [Hsh_o0 Hkeep]
        · iapply (shrTokBag_merge_lift hnd_o0 hnd_o1 hcov_o0 hcov_keep); iframe Hsh_o0 Hkeep
        isplitl [Hpso0 HU_out₁]
        · iapply hshr_3; iframe Hpso0 HU_out₁
        isplitl []
        · dsimp only [extraOutsEval, List.foldr_nil]; ipureintro; trivial
        · dsimp only [extraShrEval, List.foldr]; ipureintro; trivial

private theorem ownAbsEntry_mergeAbs_lift
    {γt : LLBC.ThreadId} {E : CoPset} {L : Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx} {ρ : SemEnv Eff}
    {q_req₀ f_out₀ q_req₁ f_out₁ : FracMap} {A₀ A₁ A : RegionAbs}
    {f₀ f₁ : BackClosure Eff}
    (hm : MergeAbs A₀ A₁ A)
    (hget₀ : ρ.getBack A₀.absId = some f₀) (hget₁ : ρ.getBack A₁.absId = some f₁)
    (hnoUncanc : ∀ ℓ, A₀.containsLoanMut ℓ = Bool.true → A₁.containsBorrowMut ℓ = Bool.true →
      A.containsLoanMut ℓ = Bool.false)
    (hnoUncancProj : ∀ σ τ₀ τ₁ R₀ R₁, AbsProj.projLoans σ τ₀ R₀ ∈ A₀.projs →
      AbsProj.projBorrows σ τ₁ R₁ ∈ A₁.projs →
      AbsProj.projLoans σ τ₀ R₀ ∉ A.projs ∧ AbsProj.projBorrows σ τ₁ R₁ ∉ A.projs)
    (hdisjProjBorrows : ∀ p ∈ A₀.projBorrowsData, ∀ q ∈ A₁.projBorrowsData, p.1 ≠ q.1)
    (huniqProjCancel : RegionAbs.uniqProjCancel A₀ A₁ = Bool.true)
    (hnd_in0 : A₀.projLoansData.Nodup) (hnd_in1 : A₁.projLoansData.Nodup)
    (hnd_out0 : A₀.projBorrowsData.Nodup) (hnd_out1 : A₁.projBorrowsData.Nodup)
    (hdisj_inProj : ∀ p ∈ A₀.projLoansData, ∀ q ∈ A₁.projLoansData, p.1 ≠ q.1)
    (hnd_lm₀ : ((regionAbsLoanMutTys A₀).map Prod.fst).Nodup)
    (hnd_lm₁ : ((regionAbsLoanMutTys A₁).map Prod.fst).Nodup)
    (hdisj_lm : ∀ p ∈ regionAbsLoanMutTys A₀, ∀ q ∈ regionAbsLoanMutTys A₁, p.1 ≠ q.1)
    (hnd_bm₀ : ((regionAbsBorrowMutTys A₀).map Prod.fst).Nodup)
    (hnd_bm₁ : ((regionAbsBorrowMutTys A₁).map Prod.fst).Nodup)
    (hdisj_bm : ∀ p ∈ regionAbsBorrowMutTys A₀, ∀ q ∈ regionAbsBorrowMutTys A₁, p.1 ≠ q.1) :
    let back : BackClosure Eff := fun inVals =>
      let inTable := A.inSlotData.zip inVals
      let argsFor₁ := A₁.inSlotData.map (lookupSlotDataVal inTable)
      LeanDev.ITree.ITree.bind (f₁ argsFor₁) fun outVals₁ =>
        let outTable₁ := A₁.outSlotData.zip outVals₁
        let argsFor₀ := A₀.inSlotData.map
          (lookupSlotDataVal (cancelProjOutTable A₀ A₁ outTable₁ ++ outTable₁ ++ inTable))
        LeanDev.ITree.ITree.bind (f₀ argsFor₀) fun outVals₀ =>
          let outTable₀ := A₀.outSlotData.zip outVals₀
          let mergedOutVals := A.outSlotData.map (lookupSlotDataVal (outTable₀ ++ outTable₁))
          LeanDev.ITree.ITree.ret mergedOutVals
    let ρ' := ρ.setBack A.absId back
    let c : FracMap := fun ℓ => if A.containsTopBorrowShrRes ℓ = Bool.true then none else f_out₁ ℓ
    let keep₁ : FracMap := fun ℓ => if A.containsTopBorrowShrRes ℓ = Bool.true then f_out₁ ℓ else none
    OwnAbsEntry (GF := GF) γt E L S S_sym ρ q_req₀ f_out₀ A₀ -∗
    OwnAbsEntry (GF := GF) γt E L S S_sym ρ q_req₁ f_out₁ A₁ -∗
    OwnAbsEntry γt E L S S_sym ρ' (FracMap.add (fun ℓ => optQpSub (q_req₀ ℓ) (c ℓ)) q_req₁)
      (FracMap.add f_out₀ keep₁) A := by
  intro back ρ' c keep₁
  obtain ⟨canc, lm₀_rem, bm₁_rem, hp_lm0, hp_lmA, hp_bm1, hp_bmA, hcb₁, hcb₂, _, hcs₄⟩ :=
    MergeAbs.slot_decomp_lift hm
  obtain ⟨htop₁, htop₂, _⟩ := MergeAbs.topBorrowShrRes_decomp_lift hm
  obtain ⟨U_in₀_shr, U_out₁_shr, hshr_1, hshr_2, hshr_3⟩ :=
    absProjShr_merge_step (GF := GF) (γt := γt) (S_sym := S_sym) hm
  obtain ⟨U_in0_mut, U_out1_mut, hmut_1, hmut_2, hmut_3⟩ :=
    absProjMut_merge_step (GF := GF) (γt := γt) (S_sym := S_sym) hm hnoUncancProj
      hdisjProjBorrows huniqProjCancel hnd_in0 hnd_in1 hnd_out0 hnd_out1 hdisj_inProj
  have hnd_lm_c0 : ((canc ++ lm₀_rem).map Prod.fst).Nodup := (hp_lm0.map Prod.fst).nodup_iff.mp hnd_lm₀
  have hnd_lm_A : ((regionAbsLoanMutTys A).map Prod.fst).Nodup := by
    rw [(hp_lmA.map Prod.fst).nodup_iff, List.map_append, List.nodup_append]
    have hnd_lr : (lm₀_rem.map Prod.fst).Nodup := by
      rw [List.map_append, List.nodup_append] at hnd_lm_c0; exact hnd_lm_c0.2.1
    refine ⟨hnd_lr, hnd_lm₁, fun a ha b hb heq => ?_⟩
    rcases List.mem_map.mp ha with ⟨p, hp, rfl⟩; rcases List.mem_map.mp hb with ⟨q, hq, rfl⟩
    exact absurd heq (hdisj_lm p (hp_lm0.symm.subset (List.mem_append_right _ hp)) q hq)
  have hnd_bm_c1 : ((canc ++ bm₁_rem).map Prod.fst).Nodup := (hp_bm1.map Prod.fst).nodup_iff.mp hnd_bm₁
  have hnd_bm_A : ((regionAbsBorrowMutTys A).map Prod.fst).Nodup := by
    rw [(hp_bmA.map Prod.fst).nodup_iff, List.map_append, List.nodup_append]
    have hnd_br : (bm₁_rem.map Prod.fst).Nodup := by
      rw [List.map_append, List.nodup_append] at hnd_bm_c1; exact hnd_bm_c1.2.1
    refine ⟨hnd_bm₀, hnd_br, fun a ha b hb heq => ?_⟩
    rcases List.mem_map.mp ha with ⟨p, hp, rfl⟩; rcases List.mem_map.mp hb with ⟨q, hq, rfl⟩
    exact absurd heq (hdisj_bm p hp q (hp_bm1.symm.subset (List.mem_append_right _ hq)))
  dsimp only [OwnAbsEntry, InterpAbs]
  iintro ⟨#Hag₀, %f₀', %raw₀, %psh₀, %pmh₀, ⟨%hf₀_eq, %hq_req₀⟩, Hraw₀, Hpsh₀, Hpmh₀, ⟨%hf_out₀, Hboth₀⟩⟩
    ⟨#Hag₁, %f₁', %raw₁, %psh₁, %pmh₁, ⟨%hf₁_eq, %hq_req₁⟩, Hraw₁, Hpsh₁, Hpmh₁, ⟨%hf_out₁, Hboth₁⟩⟩
  rw [hget₀] at hf₀_eq; cases hf₀_eq
  rw [hget₁] at hf₁_eq; cases hf₁_eq
  isplitl []
  · iapply (TriplesAddrAgree.union (R₁ := NestedShrTriple A₀.vals) (R₂ := NestedShrTriple A₁.vals)
      fun ℓs p ℓ ⟨z, hz, hT⟩ => (MergeAbs.vals_mem_lift hm z hz).imp (fun h => ⟨z, h, hT⟩) (fun h => ⟨z, h, hT⟩))
    iframe Hag₀ Hag₁
  iexists back, [], iprop(psh₀ ∗ psh₁), iprop(pmh₀ ∗ pmh₁)
  isplitl []
  · ipureintro; refine ⟨by simp [ρ', SemEnv.getBack, SemEnv.setBack], fun ℓ hs => ?_⟩
    apply hcs₄ ℓ
    rw [FracMap.add_apply, mrg_optQpAdd_isSome, Bool.or_eq_true] at hs
    rcases hs with h | h
    · cases hq : q_req₀ ℓ with
      | none => rw [hq] at h; cases hc : c ℓ <;> simp [hc, optQpSub] at h
      | some _ => simp [hq_req₀ ℓ (by rw [hq]; rfl)]
    · simp [hq_req₁ ℓ h]
  · isplitl []; · dsimp only [rawShrTokBag, BI.bigSepL]; itrivial
    isplitl [Hpsh₀ Hpsh₁]; · iframe Hpsh₀ Hpsh₁
    isplitl [Hpmh₀ Hpmh₁]; · iframe Hpmh₀ Hpmh₁
    isplitl []
    · ipureintro; intro ℓ
      rw [FracMap.add_apply, mrg_optQpAdd_isSome]
      by_cases hA : A.containsTopBorrowShrRes ℓ = Bool.true
      · have h01 := htop₁ ℓ hA
        simp only [keep₁, hA, ↓reduceIte, hf_out₀ ℓ, hf_out₁ ℓ]; exact h01
      · have h0 : (f_out₀ ℓ).isSome = Bool.false := by
          rw [hf_out₀ ℓ]; cases h0' : A₀.containsTopBorrowShrRes ℓ
          · rfl
          · exact absurd (htop₂ ℓ h0') hA
        have hA' : A.containsTopBorrowShrRes ℓ = Bool.false := Bool.eq_false_iff.mpr hA
        simp only [keep₁, hA', Bool.false_eq_true, ↓reduceIte, h0, Option.isSome_none, Bool.or_false]
    · isplit
      · icases BI.and_elim_l $$ Hboth₀ with Hrel₀
        icases BI.and_elim_l $$ Hboth₁ with Hrel₁
        iintro %hp %ls_in ⟨%hnd_in, %hcov_in⟩ Hbag _ ⟨Hpsh₀, Hpsh₁⟩ Hpsi
        icases (shrTokBag_add γt L S (fun ℓ => optQpSub (q_req₀ ℓ) (c ℓ)) q_req₁ ls_in).1 $$ Hbag with ⟨Hq₀', Hq₁⟩
        icases hshr_1 $$ Hpsi with ⟨HU_in₀, Hpsi₁⟩
        have hcov₁ : ls_in.Nodup ∧ ∀ ℓ, (q_req₁ ℓ).isSome = Bool.true → ℓ ∈ ls_in :=
          ⟨hnd_in, fun ℓ hs => hcov_in ℓ (by rw [FracMap.add_apply, mrg_optQpAdd_isSome, hs, Bool.or_true])⟩
        imod Hrel₁ $$ %hp %ls_in %hcov₁ Hq₁ Hraw₁ Hpsh₁ Hpsi₁ with ⟨%ls_o1, ⟨%hnd_o1, %hcov_o1⟩, Hsh_o1, Hpso₁⟩
        icases hshr_2 $$ [HU_in₀ Hpso₁] with ⟨Hpsi₀, HU_out₁⟩
        · iframe HU_in₀ Hpso₁
        have hsplit₁ : FracMap.add c keep₁ = f_out₁ := by
          funext ℓ; simp only [FracMap.add_apply, c, keep₁]; split <;> simp
        have hsplit_ent : shrTokBag (GF := GF) γt L S f_out₁ ls_o1 ⊢
            shrTokBag γt L S c ls_o1 ∗ shrTokBag γt L S keep₁ ls_o1 := by
          rw [← hsplit₁]; exact (shrTokBag_add γt L S c keep₁ ls_o1).1
        icases hsplit_ent $$ Hsh_o1 with ⟨Hc, Hkeep⟩
        have hcov_c : ∀ ℓ, (c ℓ).isSome = Bool.true → ℓ ∈ ls_o1 := fun ℓ hs => by
          simp only [c] at hs; split at hs
          · simp at hs
          · exact hcov_o1 ℓ hs
        have hcov_q0' : ∀ ℓ, ((fun ℓ => optQpSub (q_req₀ ℓ) (c ℓ)) ℓ).isSome = Bool.true → ℓ ∈ ls_in :=
          fun ℓ hs => hcov_in ℓ (by rw [FracMap.add_apply, mrg_optQpAdd_isSome, hs, Bool.true_or])
        ihave Hm0 : shrTokBag (GF := GF) γt L S (FracMap.add (fun ℓ => optQpSub (q_req₀ ℓ) (c ℓ)) c)
            (mergeLoans_lift ls_in ls_o1) $$ [Hq₀' Hc]
        · iapply (shrTokBag_merge_lift hnd_in hnd_o1 hcov_q0' hcov_c); iframe Hq₀' Hc
        have hle0 : ∀ ℓ, optQpLe (q_req₀ ℓ) (FracMap.add (fun ℓ => optQpSub (q_req₀ ℓ) (c ℓ)) c ℓ) :=
          fun ℓ => by rw [FracMap.add_apply]; exact optQpLe_add_sub_self_lift _ _
        icases (shrTokBag_split_le γt L S hle0 (mergeLoans_lift ls_in ls_o1)).1 $$ Hm0 with ⟨Hq₀, _⟩
        have hcov₀ : (mergeLoans_lift ls_in ls_o1).Nodup ∧
            ∀ ℓ, (q_req₀ ℓ).isSome = Bool.true → ℓ ∈ mergeLoans_lift ls_in ls_o1 := by
          refine ⟨mergeLoans_nodup_lift hnd_in, fun ℓ hs => ?_⟩
          have h := optQpLe_isSome (hle0 ℓ) hs
          rw [FracMap.add_apply, mrg_optQpAdd_isSome, Bool.or_eq_true] at h
          rcases h with h | h
          · exact mem_mergeLoans_lift.mpr (.inl (hcov_q0' ℓ h))
          · exact mem_mergeLoans_lift.mpr (.inr (hcov_c ℓ h))
        imod Hrel₀ $$ %hp %(mergeLoans_lift ls_in ls_o1) %hcov₀ Hq₀ Hraw₀ Hpsh₀ Hpsi₀ with ⟨%ls_o0, ⟨%hnd_o0, %hcov_o0⟩, Hsh_o0, Hpso₀⟩
        have hcov_keep : ∀ ℓ, (keep₁ ℓ).isSome = Bool.true → ℓ ∈ ls_o1 := fun ℓ hs => by
          simp only [keep₁] at hs; split at hs
          · exact hcov_o1 ℓ hs
          · simp at hs
        imodintro
        iexists mergeLoans_lift ls_o0 ls_o1
        isplitl []
        · ipureintro
          refine ⟨mergeLoans_nodup_lift hnd_o0, fun ℓ hs => ?_⟩
          rw [FracMap.add_apply, mrg_optQpAdd_isSome, Bool.or_eq_true] at hs
          rcases hs with h | h
          · exact mem_mergeLoans_lift.mpr (.inl (hcov_o0 ℓ h))
          · exact mem_mergeLoans_lift.mpr (.inr (hcov_keep ℓ h))
        · isplitl [Hsh_o0 Hkeep]
          · iapply (shrTokBag_merge_lift hnd_o0 hnd_o1 hcov_o0 hcov_keep); iframe Hsh_o0 Hkeep
          · iapply hshr_3; iframe Hpso₀ HU_out₁
      icases BI.and_elim_r $$ Hboth₀ with Hfun₀
      icases BI.and_elim_r $$ Hboth₁ with Hfun₁
      iintro %inHVs %Φ_panic %Ψ %ls_in ⟨%hlen_in, %hnd_in, %hcov_in⟩ Hwp Hmut Hpmut ⟨Hpm₀, Hpm₁⟩ Hbag _ ⟨Hpsh₀, Hpsh₁⟩ Hpsi
      have hlen_lA : (inHVs.take A.numLoansMut).length = (regionAbsLoanMutTys A).length := by
        rw [List.length_take, regionAbsLoanMutTys_length]
        rw [RegionAbs.numInSlots_eq] at hlen_in
        dsimp only [RegionAbs.numLoansMut, RegionAbs.projLoansData] at hlen_in ⊢; omega
      let inTable := A.inSlotData.zip inHVs
      let inTable_mut := A.loansMutData.zip (inHVs.take A.numLoansMut)
      let hvs_lm0 := lm₀_rem.map (fun p => lookupLoanDataVal inTable_mut (toTypedSlot_lift p))
      let argsFor₁_vals := A₁.inSlotData.map (lookupSlotDataVal inTable)
      let argsFor₁_mut := A₁.loansMutData.map (lookupLoanDataVal inTable_mut)
      have hlen_a1 : argsFor₁_vals.length = A₁.numInSlots := by
        dsimp only [argsFor₁_vals, RegionAbs.inSlotData]
        rw [List.length_map, List.length_append, List.length_map, A₁.loansMutData_length,
          RegionAbs.numInSlots_eq]
        dsimp only [RegionAbs.numLoansMut, RegionAbs.projLoansData]
      have hargs1_take : argsFor₁_vals.take A₁.numLoansMut = argsFor₁_mut := by
        dsimp only [argsFor₁_vals, argsFor₁_mut, RegionAbs.inSlotData]
        rw [List.map_append, List.take_left' (by
          rw [List.length_map, List.length_map, A₁.loansMutData_length]),
          List.map_map]
        exact List.map_congr_left fun p _ => mergeAbs_inSlotData_loans_eq hlen_in p.1 p.2
      let Ψ₁ : List DataVal → IProp GF := fun outVals₁ =>
        LeanDev.ITree.Iris.wpMWithFail (E := Eff) E Φ_panic
          (LeanDev.ITree.ITree.bind
            (f₀ (A₀.inSlotData.map (lookupSlotDataVal
              (cancelProjOutTable A₀ A₁ (A₁.outSlotData.zip outVals₁) ++ A₁.outSlotData.zip outVals₁ ++ inTable))))
            fun outVals₀ =>
              LeanDev.ITree.ITree.ret (A.outSlotData.map
                (lookupSlotDataVal (A₀.outSlotData.zip outVals₀ ++ A₁.outSlotData.zip outVals₁))))
          Ψ
      irevert Hwp
      dsimp only [LeanDev.ITree.Iris.wpMWithFail, back]
      rw [LeanDev.ITree.Iris.wpWithFail_bind_eq]
      iintro Hwp₁
      icases (shrTokBag_add γt L S (fun ℓ => optQpSub (q_req₀ ℓ) (c ℓ)) q_req₁ ls_in).1 $$ Hbag with ⟨Hq₀', Hq₁⟩
      icases hshr_1 $$ Hpsi with ⟨HU_in₀, Hpsi₁⟩
      icases (hmut_1 inHVs hlen_in) $$ Hpmut with ⟨HU_in0_mut, Hpmut1⟩
      let slotSep : (Loan × Ty) → DataVal → IProp GF := fun p hv => iprop(∃ (v_llbc : LLBC.Val),
        ((L p.1) ↦mut[γt] v_llbc) ∗ ⌜OwnPlainValTy p.2 v_llbc hv⌝)
      have hperm_l : slotListSep_lift slotSep (regionAbsLoanMutTys A) (inHVs.take A.numLoansMut) ⊢
          slotListSep_lift slotSep (lm₀_rem ++ regionAbsLoanMutTys A₁) (hvs_lm0 ++ argsFor₁_mut) := by
        have har : argsFor₁_mut = (regionAbsLoanMutTys A₁).map (fun p =>
            lookupLoanDataVal ((regionAbsLoanMutTys A).map toTypedSlot_lift |>.zip (inHVs.take A.numLoansMut)) (toTypedSlot_lift p)) := by
          simp [argsFor₁_mut, mrg_loansMutData_eq_map_lift, inTable_mut, List.map_map, Function.comp_def]
        have hhl : hvs_lm0 = lm₀_rem.map (fun p =>
            lookupLoanDataVal ((regionAbsLoanMutTys A).map toTypedSlot_lift |>.zip (inHVs.take A.numLoansMut)) (toTypedSlot_lift p)) := by
          simp [hvs_lm0, mrg_loansMutData_eq_map_lift, inTable_mut]
        rw [har, hhl, ← List.map_append]
        exact slotListSep_perm_lift slotSep hp_lmA.symm hnd_lm_A hlen_lA
      have hlen_lm0 : hvs_lm0.length = lm₀_rem.length := List.length_map _
      ihave Hmut_sl : slotListSep_lift slotSep (regionAbsLoanMutTys A) (inHVs.take A.numLoansMut) $$ [Hmut]
      · rw [← absMutLoanInputs_eq_slotListSep_lift]; iexact Hmut
      ihave Hmut_sp : slotListSep_lift slotSep (lm₀_rem ++ regionAbsLoanMutTys A₁) (hvs_lm0 ++ argsFor₁_mut) $$ [Hmut_sl]
      · iapply hperm_l; iexact Hmut_sl
      icases (slotListSep_append_lift slotSep hlen_lm0).1 $$ Hmut_sp with ⟨Hlm0, Hlm1⟩
      ihave Hlm1' : absMutLoanInputs (GF := GF) γt L (regionAbsLoanMutTys A₁) (argsFor₁_vals.take A₁.numLoansMut) $$ [Hlm1]
      · rw [hargs1_take, absMutLoanInputs_eq_slotListSep_lift]; iexact Hlm1
      have hcov₁ : ls_in.Nodup ∧ ∀ ℓ, (q_req₁ ℓ).isSome = Bool.true → ℓ ∈ ls_in :=
        ⟨hnd_in, fun ℓ hs => hcov_in ℓ (by rw [FracMap.add_apply, mrg_optQpAdd_isSome, hs, Bool.or_true])⟩
      imod Hfun₁ $$ %argsFor₁_vals %Φ_panic %Ψ₁ %ls_in %⟨hlen_a1, hcov₁⟩ Hwp₁ Hlm1' Hpmut1 Hpm₁ Hq₁ Hraw₁ Hpsh₁ Hpsi₁ with
        ⟨%outHVs₁, %ls_o1, ⟨%hlen_o1, %hnd_o1, %hcov_o1⟩, HΨ₁, Hbm1_all, Hpout1, Hsh_o1, Hpso1⟩
      icases hshr_2 $$ [HU_in₀ Hpso1] with ⟨Hpsi₀, HU_out₁⟩
      · iframe HU_in₀ Hpso1
      icases (hmut_2 inHVs outHVs₁ hlen_in hlen_o1) $$ [HU_in0_mut Hpout1] with ⟨Hpmut0, HU_out1_mut⟩
      · iframe HU_in0_mut Hpout1
      let outTable₁ := A₁.outSlotData.zip outHVs₁
      let outTable₁_mut := A₁.borrowsMutData.zip (outHVs₁.take A₁.numBorrowsMut)
      let hvs_canc := canc.map (fun p => lookupLoanDataVal outTable₁_mut (toTypedSlot_lift p))
      let hvs_bm1 := bm₁_rem.map (fun p => lookupLoanDataVal outTable₁_mut (toTypedSlot_lift p))
      let argsFor₀_vals := A₀.inSlotData.map
        (lookupSlotDataVal (cancelProjOutTable A₀ A₁ outTable₁ ++ outTable₁ ++ inTable))
      let argsFor₀_mut := A₀.loansMutData.map (lookupLoanDataVal (outTable₁_mut ++ inTable_mut))
      have hlen_a0 : argsFor₀_vals.length = A₀.numInSlots := by
        dsimp only [argsFor₀_vals, RegionAbs.inSlotData]
        rw [List.length_map, List.length_append, List.length_map, A₀.loansMutData_length,
          RegionAbs.numInSlots_eq]
        dsimp only [RegionAbs.numLoansMut, RegionAbs.projLoansData]
      have hargs0_take : argsFor₀_vals.take A₀.numLoansMut = argsFor₀_mut := by
        dsimp only [argsFor₀_vals, argsFor₀_mut, RegionAbs.inSlotData]
        rw [List.map_append, List.take_left' (by
          rw [List.length_map, List.length_map, A₀.loansMutData_length]),
          List.map_map]
        exact List.map_congr_left fun p _ => mergeAbs_lookup_loan_cancelProj hlen_in hlen_o1 p.1 p.2
      let Ψ₀ : List DataVal → IProp GF := fun outVals₀ =>
        LeanDev.ITree.Iris.wpMWithFail (E := Eff) E Φ_panic
          (LeanDev.ITree.ITree.ret (A.outSlotData.map
            (lookupSlotDataVal (A₀.outSlotData.zip outVals₀ ++ outTable₁))))
          Ψ
      irevert HΨ₁
      dsimp only [Ψ₁, LeanDev.ITree.Iris.wpMWithFail]
      rw [LeanDev.ITree.Iris.wpWithFail_bind_eq]
      iintro Hwp₀
      have hsplit₁ : FracMap.add c keep₁ = f_out₁ := by
        funext ℓ; simp only [FracMap.add_apply, c, keep₁]; split <;> simp
      have hsplit_ent : shrTokBag (GF := GF) γt L S f_out₁ ls_o1 ⊢
          shrTokBag γt L S c ls_o1 ∗ shrTokBag γt L S keep₁ ls_o1 := by
        rw [← hsplit₁]; exact (shrTokBag_add γt L S c keep₁ ls_o1).1
      icases hsplit_ent $$ Hsh_o1 with ⟨Hc, Hkeep⟩
      have hlen_b1 : (outHVs₁.take A₁.numBorrowsMut).length = (regionAbsBorrowMutTys A₁).length := by
        rw [List.length_take, regionAbsBorrowMutTys_length]
        rw [RegionAbs.numOutSlots_eq] at hlen_o1
        dsimp only [RegionAbs.numBorrowsMut, RegionAbs.projBorrowsData] at hlen_o1 ⊢; omega
      have hperm_b1 : slotListSep_lift slotSep (regionAbsBorrowMutTys A₁) (outHVs₁.take A₁.numBorrowsMut) ⊢
          slotListSep_lift slotSep (canc ++ bm₁_rem) (hvs_canc ++ hvs_bm1) := by
        have hc_eq : hvs_canc = canc.map (fun p => lookupLoanDataVal ((regionAbsBorrowMutTys A₁).map toTypedSlot_lift |>.zip (outHVs₁.take A₁.numBorrowsMut)) (toTypedSlot_lift p)) := by
          simp [hvs_canc, mrg_borrowsMutData_eq_map_lift, outTable₁_mut]
        have hb_eq : hvs_bm1 = bm₁_rem.map (fun p => lookupLoanDataVal ((regionAbsBorrowMutTys A₁).map toTypedSlot_lift |>.zip (outHVs₁.take A₁.numBorrowsMut)) (toTypedSlot_lift p)) := by
          simp [hvs_bm1, mrg_borrowsMutData_eq_map_lift, outTable₁_mut]
        rw [hc_eq, hb_eq, ← List.map_append]
        exact slotListSep_perm_lift slotSep hp_bm1.symm hnd_bm₁ hlen_b1
      have hlen_canc : hvs_canc.length = canc.length := List.length_map _
      ihave Hbm1_sl : slotListSep_lift slotSep (regionAbsBorrowMutTys A₁) (outHVs₁.take A₁.numBorrowsMut) $$ [Hbm1_all]
      · rw [← absMutBorrowOutputs_eq_slotListSep_lift]; iexact Hbm1_all
      ihave Hbm1_sp : slotListSep_lift slotSep (canc ++ bm₁_rem) (hvs_canc ++ hvs_bm1) $$ [Hbm1_sl]
      · iapply hperm_b1; iexact Hbm1_sl
      icases (slotListSep_append_lift slotSep hlen_canc).1 $$ Hbm1_sp with ⟨Hcanc, Hbm1⟩
      have hargs0_eq : argsFor₀_mut = (regionAbsLoanMutTys A₀).map (fun p =>
          lookupLoanDataVal (((canc ++ lm₀_rem).map toTypedSlot_lift).zip (hvs_canc ++ hvs_lm0)) (toTypedSlot_lift p)) := by
        simp only [argsFor₀_mut, mrg_loansMutData_eq_map_lift, List.map_map, Function.comp_def]
        refine List.map_congr_left fun p hp => ?_
        have hnd_canc : (canc.map Prod.fst).Nodup := by
          rw [List.map_append, List.nodup_append] at hnd_lm_c0; exact hnd_lm_c0.1
        have hnd_lr' : (lm₀_rem.map Prod.fst).Nodup := by
          rw [List.map_append, List.nodup_append] at hnd_lm_c0; exact hnd_lm_c0.2.1
        have hp_c0 := hp_lm0.subset hp
        rcases List.mem_append.mp hp_c0 with hpc | hpl
        · rw [mrg_lookupLoanDataVal_append_left_lift hlen_canc hpc]
          have hmem_o1 : toTypedSlot_lift p ∈ outTable₁_mut.map Prod.fst := by
            rw [List.map_fst_zip (Nat.le_of_eq (by rw [mrg_borrowsMutData_length_lift]; exact (hlen_b1.trans (regionAbsBorrowMutTys_length A₁)).symm)),
              mrg_borrowsMutData_eq_map_lift]
            exact List.mem_map_of_mem (hp_bm1.symm.subset (List.mem_append_left _ hpc))
          rw [lookupLoanDataVal_append_of_mem_lift hmem_o1]
          dsimp only [hvs_canc]
          exact (mrg_lookupLoanDataVal_zip_map_lift canc (fun q => lookupLoanDataVal outTable₁_mut q) hnd_canc hpc).symm
        · have hnot_c : p.1 ∉ canc.map Prod.fst := fun hm => by
            rw [List.map_append, List.nodup_append] at hnd_lm_c0
            exact hnd_lm_c0.2.2 p.1 hm p.1 (List.mem_map_of_mem hpl) rfl
          have hnot_b1 : p.1 ∉ (regionAbsBorrowMutTys A₁).map Prod.fst := fun hm => by
            rcases List.mem_map.mp hm with ⟨q, hq, hqp⟩
            have hcA := mem_regionAbsLoanMutTys_containsLoanMut_lift (A := A) (hp_lmA.symm.subset (List.mem_append_left _ hpl))
            have hc0 := mem_regionAbsLoanMutTys_containsLoanMut_lift hp
            have hc1 := mem_regionAbsBorrowMutTys_containsBorrowMut_lift hq
            rw [hqp] at hc1
            rw [hnoUncanc p.1 hc0 hc1] at hcA; cases hcA
          have hnot_o1 : (toTypedSlot_lift p).1 ∉ outTable₁_mut.map (fun e => e.1.1) := by
            rw [show outTable₁_mut.map (fun e => e.1.1) = (outTable₁_mut.map Prod.fst).map Prod.fst from (List.map_map).symm,
              List.map_fst_zip (Nat.le_of_eq (by rw [mrg_borrowsMutData_length_lift]; exact (hlen_b1.trans (regionAbsBorrowMutTys_length A₁)).symm)),
              mrg_borrowsMutData_eq_map_lift, List.map_map]
            simpa [toTypedSlot_lift, Function.comp_def] using hnot_b1
          rw [mrg_lookupLoanDataVal_append_right_lift hlen_canc hnot_c, lookupLoanDataVal_append_of_not_mem_lift hnot_o1]
          dsimp only [hvs_lm0]
          exact (mrg_lookupLoanDataVal_zip_map_lift lm₀_rem (fun q => lookupLoanDataVal inTable_mut q) hnd_lr' hpl).symm
      ihave Hlm0_in : absMutLoanInputs (GF := GF) γt L (regionAbsLoanMutTys A₀) (argsFor₀_vals.take A₀.numLoansMut) $$ [Hcanc Hlm0]
      · rw [hargs0_take, absMutLoanInputs_eq_slotListSep_lift, hargs0_eq]
        iapply (slotListSep_perm_lift slotSep hp_lm0 hnd_lm_c0 (by simp [hvs_canc, hvs_lm0]))
        iapply (slotListSep_append_lift slotSep hlen_canc).2; iframe Hcanc Hlm0
      have hcov_c : ∀ ℓ, (c ℓ).isSome = Bool.true → ℓ ∈ ls_o1 := fun ℓ hs => by
        simp only [c] at hs; split at hs
        · simp at hs
        · exact hcov_o1 ℓ hs
      have hcov_q0' : ∀ ℓ, ((fun ℓ => optQpSub (q_req₀ ℓ) (c ℓ)) ℓ).isSome = Bool.true → ℓ ∈ ls_in :=
        fun ℓ hs => hcov_in ℓ (by rw [FracMap.add_apply, mrg_optQpAdd_isSome, hs, Bool.true_or])
      ihave Hm0 : shrTokBag (GF := GF) γt L S (FracMap.add (fun ℓ => optQpSub (q_req₀ ℓ) (c ℓ)) c)
          (mergeLoans_lift ls_in ls_o1) $$ [Hq₀' Hc]
      · iapply (shrTokBag_merge_lift hnd_in hnd_o1 hcov_q0' hcov_c); iframe Hq₀' Hc
      have hle0 : ∀ ℓ, optQpLe (q_req₀ ℓ) (FracMap.add (fun ℓ => optQpSub (q_req₀ ℓ) (c ℓ)) c ℓ) :=
        fun ℓ => by rw [FracMap.add_apply]; exact optQpLe_add_sub_self_lift _ _
      icases (shrTokBag_split_le γt L S hle0 (mergeLoans_lift ls_in ls_o1)).1 $$ Hm0 with ⟨Hq₀, _⟩
      have hcov₀ : (mergeLoans_lift ls_in ls_o1).Nodup ∧
          ∀ ℓ, (q_req₀ ℓ).isSome = Bool.true → ℓ ∈ mergeLoans_lift ls_in ls_o1 := by
        refine ⟨mergeLoans_nodup_lift hnd_in, fun ℓ hs => ?_⟩
        have h := optQpLe_isSome (hle0 ℓ) hs
        rw [FracMap.add_apply, mrg_optQpAdd_isSome, Bool.or_eq_true] at h
        rcases h with h | h
        · exact mem_mergeLoans_lift.mpr (.inl (hcov_q0' ℓ h))
        · exact mem_mergeLoans_lift.mpr (.inr (hcov_c ℓ h))
      imod Hfun₀ $$ %argsFor₀_vals %Φ_panic %Ψ₀ %(mergeLoans_lift ls_in ls_o1) %⟨hlen_a0, hcov₀⟩
          Hwp₀ Hlm0_in Hpmut0 Hpm₀ Hq₀ Hraw₀ Hpsh₀ Hpsi₀ with
        ⟨%outHVs₀, %ls_o0, ⟨%hlen_o0, %hnd_o0, %hcov_o0⟩, HΨ₀, Hbm0, Hpout0, Hsh_o0, Hpso0⟩
      irevert HΨ₀
      dsimp only [Ψ₀, LeanDev.ITree.Iris.wpMWithFail]
      rw [LeanDev.ITree.Iris.wpWithFail_ret]
      iintro HΨ_fupd
      imod HΨ_fupd with HΨ
      let outTable₀ := A₀.outSlotData.zip outHVs₀
      let outTable₀_mut := A₀.borrowsMutData.zip (outHVs₀.take A₀.numBorrowsMut)
      let mergedOut_vals := A.outSlotData.map (lookupSlotDataVal (outTable₀ ++ outTable₁))
      let mergedOut_mut := A.borrowsMutData.map (lookupLoanDataVal (outTable₀_mut ++ outTable₁_mut))
      have hlen_mout : mergedOut_vals.length = A.numOutSlots := by
        dsimp only [mergedOut_vals, RegionAbs.outSlotData]
        rw [List.length_map, List.length_append, List.length_map, A.borrowsMutData_length,
          RegionAbs.numOutSlots_eq]
        dsimp only [RegionAbs.numBorrowsMut, RegionAbs.projBorrowsData]
      have hmout_take : mergedOut_vals.take A.numBorrowsMut = mergedOut_mut := by
        dsimp only [mergedOut_vals, mergedOut_mut, RegionAbs.outSlotData]
        rw [List.map_append, List.take_left' (by
          rw [List.length_map, List.length_map, A.borrowsMutData_length]),
          List.map_map]
        exact List.map_congr_left fun p _ => mergeAbs_lookup_loan_out hlen_o0 hlen_o1 p.1 p.2
      have hlen_b0 : (outHVs₀.take A₀.numBorrowsMut).length = (regionAbsBorrowMutTys A₀).length := by
        rw [List.length_take, regionAbsBorrowMutTys_length]
        rw [RegionAbs.numOutSlots_eq] at hlen_o0
        dsimp only [RegionAbs.numBorrowsMut, RegionAbs.projBorrowsData] at hlen_o0 ⊢; omega
      have hmout_eq : mergedOut_mut = (regionAbsBorrowMutTys A).map (fun p =>
          lookupLoanDataVal (((regionAbsBorrowMutTys A₀ ++ bm₁_rem).map toTypedSlot_lift).zip
            (outHVs₀.take A₀.numBorrowsMut ++ hvs_bm1)) (toTypedSlot_lift p)) := by
        simp only [mergedOut_mut, mrg_borrowsMutData_eq_map_lift, List.map_map, Function.comp_def]
        refine List.map_congr_left fun p hp => ?_
        have hnd_br : (bm₁_rem.map Prod.fst).Nodup := by
          rw [List.map_append, List.nodup_append] at hnd_bm_c1; exact hnd_bm_c1.2.1
        rcases List.mem_append.mp (hp_bmA.subset hp) with hp0 | hp1
        · rw [mrg_lookupLoanDataVal_append_left_lift hlen_b0 hp0]
          have hmem_o0 : toTypedSlot_lift p ∈ outTable₀_mut.map Prod.fst := by
            rw [List.map_fst_zip (Nat.le_of_eq (by rw [mrg_borrowsMutData_length_lift]; exact (hlen_b0.trans (regionAbsBorrowMutTys_length A₀)).symm)),
              mrg_borrowsMutData_eq_map_lift]
            exact List.mem_map_of_mem hp0
          rw [lookupLoanDataVal_append_of_mem_lift hmem_o0]; simp [outTable₀_mut, mrg_borrowsMutData_eq_map_lift]
        · have hnot_b0 : p.1 ∉ (regionAbsBorrowMutTys A₀).map Prod.fst := fun hm => by
            rcases List.mem_map.mp hm with ⟨q, hq, hqp⟩
            exact hdisj_bm q hq p (hp_bm1.symm.subset (List.mem_append_right _ hp1)) hqp
          have hnot_o0 : (toTypedSlot_lift p).1 ∉ outTable₀_mut.map (fun e => e.1.1) := by
            rw [show outTable₀_mut.map (fun e => e.1.1) = (outTable₀_mut.map Prod.fst).map Prod.fst from (List.map_map).symm,
              List.map_fst_zip (Nat.le_of_eq (by rw [mrg_borrowsMutData_length_lift]; exact (hlen_b0.trans (regionAbsBorrowMutTys_length A₀)).symm)),
              mrg_borrowsMutData_eq_map_lift, List.map_map]
            simpa [toTypedSlot_lift, Function.comp_def] using hnot_b0
          rw [mrg_lookupLoanDataVal_append_right_lift hlen_b0 hnot_b0, lookupLoanDataVal_append_of_not_mem_lift hnot_o0]
          dsimp only [hvs_bm1]
          exact (mrg_lookupLoanDataVal_zip_map_lift bm₁_rem (fun q => lookupLoanDataVal outTable₁_mut q) hnd_br hp1).symm
      have hnd_bm_comb : ((regionAbsBorrowMutTys A₀ ++ bm₁_rem).map Prod.fst).Nodup := by
        rw [List.map_append, List.nodup_append]
        have hnd_br : (bm₁_rem.map Prod.fst).Nodup := by
          rw [List.map_append, List.nodup_append] at hnd_bm_c1; exact hnd_bm_c1.2.1
        exact ⟨hnd_bm₀, hnd_br, fun a ha b hb heq => by
          rcases List.mem_map.mp ha with ⟨p, hp, rfl⟩; rcases List.mem_map.mp hb with ⟨q, hq, rfl⟩
          exact hdisj_bm p hp q (hp_bm1.symm.subset (List.mem_append_right _ hq)) heq⟩
      have hcov_keep : ∀ ℓ, (keep₁ ℓ).isSome = Bool.true → ℓ ∈ ls_o1 := fun ℓ hs => by
        simp only [keep₁] at hs; split at hs
        · exact hcov_o1 ℓ hs
        · simp at hs
      imodintro
      iexists mergedOut_vals, mergeLoans_lift ls_o0 ls_o1
      isplitl []
      · ipureintro
        refine ⟨hlen_mout, mergeLoans_nodup_lift hnd_o0, fun ℓ hs => ?_⟩
        rw [FracMap.add_apply, mrg_optQpAdd_isSome, Bool.or_eq_true] at hs
        rcases hs with h | h
        · exact mem_mergeLoans_lift.mpr (.inl (hcov_o0 ℓ h))
        · exact mem_mergeLoans_lift.mpr (.inr (hcov_keep ℓ h))
      iframe HΨ
      isplitl [Hbm0 Hbm1]
      · ihave Hbm0_sl : slotListSep_lift slotSep (regionAbsBorrowMutTys A₀) (outHVs₀.take A₀.numBorrowsMut) $$ [Hbm0]
        · rw [← absMutBorrowOutputs_eq_slotListSep_lift]; iexact Hbm0
        rw [hmout_take, absMutBorrowOutputs_eq_slotListSep_lift, hmout_eq]
        iapply (slotListSep_perm_lift slotSep hp_bmA hnd_bm_comb (by simp [hlen_b0, hvs_bm1]))
        iapply (slotListSep_append_lift slotSep hlen_b0).2
        iframe Hbm0_sl Hbm1
      isplitl [Hpout0 HU_out1_mut]
      · dsimp only [mergedOut_vals, RegionAbs.outSlotData]
        rw [List.map_append, List.drop_left' (by
          rw [List.length_map, List.length_map, A.borrowsMutData_length])]
        have hd_eq : A.projBorrowsData.map (lookupSlotDataVal (outTable₀ ++ outTable₁)) =
            ((A.outSlotData.map (lookupSlotDataVal (A₀.outSlotData.zip outHVs₀ ++ A₁.outSlotData.zip outHVs₁))).drop A.numBorrowsMut) := by
          dsimp only [RegionAbs.outSlotData, outTable₀, outTable₁]
          rw [List.map_append, List.drop_left' (by
            rw [List.length_map, List.length_map, A.borrowsMutData_length])]
        rw [hd_eq]
        iapply (hmut_3 outHVs₀ outHVs₁ hlen_o0 hlen_o1); iframe Hpout0 HU_out1_mut
      isplitl [Hsh_o0 Hkeep]
      · iapply (shrTokBag_merge_lift hnd_o0 hnd_o1 hcov_o0 hcov_keep); iframe Hsh_o0 Hkeep
      · iapply hshr_3; iframe Hpso0 HU_out₁

theorem stateRel_mergeAbs_nested_sound {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    {γt : LLBC.ThreadId} {M : CoPset} {R : Type}
    {bMap : Var → Option PL.BlockId} {qTargets : FracMap}
    {L_ext : Loan → Option LLBC.Loan} {S_ext : ShrCtx} {ctx : NestedResCtx GF}
    (hctx : UniversalNestedCtxWF ctx)
    {Ω_l : State} {ρ : SemEnv Eff} {A₀ A₁ A : RegionAbs} {k_r k_l : ContITree Eff R}
    {Φ_fail : LeanDev.ITree.Iris.FailPost GF} {Φ : R → IProp GF}
    (hwf : NestedReorgBaseWF Ω_l ρ)
    (hA₀ : Ω_l.findAbs? A₀.absId = some A₀) (hA₁ : Ω_l.findAbs? A₁.absId = some A₁)
    (hne : A₀.absId ≠ A₁.absId) (hm : MergeAbsITree A₀ A₁ A k_r k_l)
    (huniq₀ : Ω_l.UniqueAbsAt A₀.absId) (huniq₁ : Ω_l.UniqueAbsAt A₁.absId)
    (hfreshAbs : ((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).FreshAbsId A.absId)
    (hnoDupShr : ∀ ℓ : Loan, A₁.containsBorrowShrRes ℓ = Bool.true → A.containsBorrowShrRes ℓ = Bool.false →
      ¬ ((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).containsLoanShr ℓ)
    (hnoDupMut : ∀ ℓ : Loan, A₀.containsLoanMut ℓ = Bool.true → A.containsLoanMut ℓ = Bool.false →
      ((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).FreshLoan ℓ ∧ A.containsLoan ℓ = Bool.false)
    (hnoUncanc : ∀ ℓ, A₀.containsLoanMut ℓ = Bool.true → A₁.containsBorrowMut ℓ = Bool.true →
      A.containsLoanMut ℓ = Bool.false)
    (hnoUncancProj : ∀ (σ : SymId) (τ₀ τ₁ : Ty) (R₀ R₁ : List RegionVar),
      AbsProj.projLoans σ τ₀ R₀ ∈ A₀.projs → AbsProj.projBorrows σ τ₁ R₁ ∈ A₁.projs →
        AbsProj.projLoans σ τ₀ R₀ ∉ A.projs ∧ AbsProj.projBorrows σ τ₁ R₁ ∉ A.projs)
    (hdisjProjBorrows : ∀ p ∈ A₀.projBorrowsData, ∀ q ∈ A₁.projBorrowsData, p.1 ≠ q.1)
    (huniqProjCancel : RegionAbs.uniqProjCancel A₀ A₁ = Bool.true)
    (hnoWaiter : ∀ C ∈ Ω_l.abs, C.absId ≠ A₀.absId → C.absId ≠ A₁.absId →
      A₀.absId ∉ C.waitsOn ∧ A₁.absId ∉ C.waitsOn)
    (hnoCancelBorrow : ∀ ℓ τ R, (∃ C ∈ Ω_l.abs, AbsProj.pendingProjLoans ℓ τ R ∈ C.projs) →
      (Val.borrowMut ℓ (.ignored τ) ∈ A₀.vals ∨ Val.borrowMut ℓ (.ignored τ) ∈ A₁.vals) →
      Val.borrowMut ℓ (.ignored τ) ∈ A.vals)
    (hnoCancelLoan : ∀ ℓ τ R, (∃ C ∈ Ω_l.abs, AbsProj.pendingProjBorrows ℓ τ R ∈ C.projs) →
      (A₀.containsLoanMut ℓ = Bool.true ∨ A₁.containsLoanMut ℓ = Bool.true) →
      A.containsLoanMut ℓ = Bool.true)
    (hwaits₀ : A₀.waitsOn = []) (hwaits₁ : A₁.waitsOn = [])
    (hnoPending₀ : ∀ p ∈ A₀.projs, p.isPending = Bool.false)
    (hnoPending₁ : ∀ p ∈ A₁.projs, p.isPending = Bool.false)
    (hchild₀ : A₀.childOutTys = []) (hchild₁ : A₁.childOutTys = [])
    {S_sym_ext : SymCtx} :
    ⊢ OwnStateNestedBaseFrameAt (GF := GF) γt M bMap qTargets L_ext S_ext ctx Ω_l ρ S_sym_ext -∗
      LeanDev.ITree.Iris.wpMWithFail M Φ_fail (k_l ρ) Φ ={M}=∗
      ∃ ρ' ctx', ⌜NestedReorgBaseWF (((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).pushAbs A) ρ' ∧
          UniversalNestedCtxWF ctx'⌝ ∗
        OwnStateNestedBaseFrameAt γt M bMap qTargets L_ext S_ext ctx'
          (((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).pushAbs A) ρ' S_sym_ext ∗
        LeanDev.ITree.Iris.wpMWithFail M Φ_fail (k_r ρ') Φ := by
  let Ω₁ := Ω_l.removeAbs A₀.absId; let Ω₂ := Ω₁.removeAbs A₁.absId; let Ω_r := Ω₂.pushAbs A
  have hmem₀ := List.mem_of_find?_eq_some hA₀; have hmem₁ := List.mem_of_find?_eq_some hA₁
  have hmem₁' : A₁ ∈ Ω₁.abs := List.mem_filter.mpr ⟨hmem₁, by simp [hne.symm]⟩
  have hnd_lm₀ := nodup_loansMut_of_mem_lift hwf.wf hmem₀
  have hnd_lm₁ := nodup_loansMut_of_mem_lift hwf.wf hmem₁
  have hdisj_lm := disj_loansMut_of_mem_lift hwf.wf hmem₀ hmem₁ hne
  have hnd_bm₀ := nodup_borrowsMut_of_mem_lift hwf.wf hmem₀
  have hnd_bm₁ := nodup_borrowsMut_of_mem_lift hwf.wf hmem₁
  have hdisj_bm := disj_borrowsMut_of_mem_lift hwf.wf hmem₀ hmem₁ hne
  have hfind_st : ∀ ℓ, Ω_r.findSharedLoanVal? ℓ = Ω_l.findSharedLoanVal? ℓ :=
    fun ℓ => findSharedLoanVal?_mergeAbs hwf.wf.allUniqueAbs hwf.uniqueLoanShr hA₀ hA₁ hne hm.toMergeAbs ℓ
  iintro Hst Hwp
  ieval (unfold OwnStateNestedBaseFrameAt) at Hst
  icases Hst with ⟨%L, %S, %S_sym, %uMap, %fracsEnv, %loanFracsEnv, %fracsReq, %fracsOut,
    %f_pool, %ls_pool, %hpin, Hst⟩
  ieval (unfold OwnStateNested) at Hst
  icases Hst with ⟨%edges, ⟨⟨%hnd, %hsb_nd, %hsb_some, %hproj_some, %hls, %hcov, %hpool_res,
    %hshr_e, %hshr_a, %hqt, %hS, %hval, %hagree, %hL_ext, %hS_ext, %hdag⟩, %hedges⟩,
    Henv, Habs, Hpool, Hsb⟩
  have hnd₁ : (Ω₁.abs.map RegionAbs.absId).Nodup := State.absIds_nodup_removeAbs hnd A₀.absId
  have hfreshA : A.absId ∉ Ω₂.abs.map RegionAbs.absId := fun hm_a => by
    rcases List.mem_map.mp hm_a with ⟨B, hB, hBid⟩
    exact hfreshAbs ⟨B, hB, hBid⟩
  icases (OwnAbsListNested.focus_abs hnd hmem₀).1 $$ Habs with ⟨HA₀, Habs₁⟩
  ihave Habs₁' : OwnAbsListNested (GF := GF) γt M L S S_sym ρ ctx fracsReq fracsOut Ω₁.abs
      (edgesExtraOuts edges) (edgesExtraIns edges) (edgesExtraShrOuts edges) (edgesExtraShrIns edges) $$ [Habs₁]
  · dsimp only [Ω₁, State.removeAbs]; iexact Habs₁
  icases (OwnAbsListNested.focus_abs hnd₁ hmem₁').1 $$ Habs₁' with ⟨HA₁, Hrest⟩
  icases ownAbsEntryNested_getBack_lift $$ HA₀ with ⟨HA₀, %hb₀⟩
  icases ownAbsEntryNested_getBack_lift $$ HA₁ with ⟨HA₁, %hb₁⟩
  cases hget₀ : ρ.getBack A₀.absId with
  | none => simp [hget₀] at hb₀
  | some f₀ =>
  cases hget₁ : ρ.getBack A₁.absId with
  | none => simp [hget₁] at hb₁
  | some f₁ =>
  let back : BackClosure Eff := fun inVals =>
    let inTable := A.inSlotData.zip inVals
    let argsFor₁ := A₁.inSlotData.map (lookupSlotDataVal inTable)
    LeanDev.ITree.ITree.bind (f₁ argsFor₁) fun outVals₁ =>
      let outTable₁ := A₁.outSlotData.zip outVals₁
      let argsFor₀ := A₀.inSlotData.map
        (lookupSlotDataVal (cancelProjOutTable A₀ A₁ outTable₁ ++ outTable₁ ++ inTable))
      LeanDev.ITree.ITree.bind (f₀ argsFor₀) fun outVals₀ =>
        let outTable₀ := A₀.outSlotData.zip outVals₀
        let mergedOutVals := A.outSlotData.map (lookupSlotDataVal (outTable₀ ++ outTable₁))
        LeanDev.ITree.ITree.ret mergedOutVals
  let ρ' := ρ.setBack A.absId back
  have hρ_sym : ∀ σ, ρ'.vars.lookup? (.sym σ) = ρ.vars.lookup? (.sym σ) := fun σ => rfl
  have hwf' := hwf.preserves_mergeAbs hA₀ hA₁ hne hm huniq₀ huniq₁ hfreshAbs hnoDupShr hnoDupMut hnoUncanc
    hnoUncancProj hdisjProjBorrows huniqProjCancel hnoWaiter hnoCancelBorrow hnoCancelLoan
    hwaits₀ hwaits₁ hnoPending₀ hnoPending₁ hchild₀ hchild₁ hρ_sym
  have hm0 := hm.toMergeAbs
  irevert Hwp
  cases hm
  dsimp only [synthesizeMergeAbsITree]
  rw [hget₁, hget₀]
  dsimp only
  iintro Hwp
  let ctx' := rbFreshCtx ctx A.absId
  have hctx' : UniversalNestedCtxWF ctx' :=
    { loanChildSlot_isChildOut := hctx.loanChildSlot_isChildOut
      hresLoan_indep := hctx.hresLoan_indep
      hresLoan_dup := hctx.hresLoan_dup
      hresBor_dup := hctx.hresBor_dup }
  imodintro; iexists ρ', ctx'; isplitl []; · ipureintro; exact ⟨hwf', hctx'⟩
  isplitr [Hwp]
  · let mergeF : (AbsId → FracMap) → AbsId → FracMap := fun fr a =>
      if a == A.absId then FracMap.add (fr A₀.absId) (fr A₁.absId) else fr a
    let cF : FracMap := fun ℓ => if A.containsTopBorrowShrRes ℓ = Bool.true then none else fracsOut A₁.absId ℓ
    let keepF : FracMap := fun ℓ => if A.containsTopBorrowShrRes ℓ = Bool.true then fracsOut A₁.absId ℓ else none
    let fracsReq' : AbsId → FracMap := fun a => if a == A.absId then
        FracMap.add (fun ℓ => optQpSub (fracsReq A₀.absId ℓ) (cF ℓ)) (fracsReq A₁.absId) else fracsReq a
    let fracsOut' : AbsId → FracMap := fun a => if a == A.absId then FracMap.add (fracsOut A₀.absId) keepF
      else fracsOut a
    have hmF_ne : ∀ fr : AbsId → FracMap, ∀ B ∈ Ω₂.abs, mergeF fr B.absId = fr B.absId := fun fr B hB => by
      have hne_B : B.absId ≠ A.absId := fun he => hfreshA (he ▸ List.mem_map_of_mem hB)
      simp [mergeF, hne_B]
    have hmF_A : ∀ fr : AbsId → FracMap, mergeF fr A.absId = FracMap.add (fr A₀.absId) (fr A₁.absId) :=
      fun fr => by simp [mergeF]
    have hfold_gen : ∀ fr : AbsId → FracMap, foldAbsFrac Ω_r.abs (mergeF fr) = foldAbsFrac Ω_l.abs fr := by
      intro fr
      have hf0 : foldAbsFrac Ω_l.abs fr = FracMap.add (fr A₀.absId) (foldAbsFrac Ω₁.abs fr) :=
        foldAbsFrac_removeAbs fr hmem₀ hnd
      have hf1 : foldAbsFrac Ω₁.abs fr = FracMap.add (fr A₁.absId) (foldAbsFrac Ω₂.abs fr) :=
        foldAbsFrac_removeAbs fr hmem₁' hnd₁
      have hf_con : foldAbsFrac Ω₂.abs (mergeF fr) = foldAbsFrac Ω₂.abs fr :=
        foldAbsFrac_congr fun B hB => hmF_ne fr B hB
      change foldAbsFrac (Ω₂.abs ++ [A]) (mergeF fr) = foldAbsFrac Ω_l.abs fr
      rw [foldAbsFrac_append, foldAbsFrac_cons, foldAbsFrac_nil, hf_con, FracMap.add_empty, hmF_A]
      rw [FracMap.add_comm (f := foldAbsFrac Ω₂.abs fr), FracMap.add_assoc, ← hf1, ← hf0]
    have hfo_ne : ∀ B ∈ Ω₂.abs, fracsOut' B.absId = fracsOut B.absId := fun B hB => by
      have hne_B : B.absId ≠ A.absId := fun he => hfreshA (he ▸ List.mem_map_of_mem hB)
      simp [fracsOut', hne_B]
    have hfold_r : ∀ fr : AbsId → FracMap,
        foldAbsFrac Ω_r.abs fr = FracMap.add (foldAbsFrac Ω₂.abs fr) (fr A.absId) := by
      intro fr; change foldAbsFrac (Ω₂.abs ++ [A]) fr = _
      rw [foldAbsFrac_append, foldAbsFrac_cons, foldAbsFrac_nil, FracMap.add_empty]
    have hsplit₁ : ∀ ℓ, fracsOut A₁.absId ℓ = optQpAdd (cF ℓ) (keepF ℓ) := fun ℓ => by
      simp only [cF, keepF]; split <;> simp
    have hfold_c : ∀ ℓ, foldAbsFrac Ω_l.abs fracsOut ℓ =
        optQpAdd (foldAbsFrac Ω_r.abs fracsOut' ℓ) (cF ℓ) := by
      intro ℓ
      have hL : foldAbsFrac Ω_l.abs fracsOut ℓ =
          optQpAdd (foldAbsFrac Ω₂.abs fracsOut ℓ) (optQpAdd (fracsOut A₀.absId ℓ) (fracsOut A₁.absId ℓ)) := by
        have h1 := congrFun (hfold_gen fracsOut) ℓ
        rw [← h1, hfold_r, FracMap.add_apply, hmF_A, FracMap.add_apply,
          foldAbsFrac_congr (fun B hB => hmF_ne fracsOut B hB)]
      have hR : foldAbsFrac Ω_r.abs fracsOut' ℓ =
          optQpAdd (foldAbsFrac Ω₂.abs fracsOut ℓ) (optQpAdd (fracsOut A₀.absId ℓ) (keepF ℓ)) := by
        rw [hfold_r, FracMap.add_apply, foldAbsFrac_congr hfo_ne]
        simp only [fracsOut', beq_self_eq_true, ↓reduceIte, FracMap.add_apply]
      rw [hL, hR, hsplit₁ ℓ]; exact mrg_optQp_rearrange_lift _ _ _ _
    have hFt : ∀ ℓ, FracMap.add f_pool (FracMap.add (foldEnvFrac Ω_l.env fracsEnv) (foldAbsFrac Ω_l.abs fracsOut)) ℓ =
        optQpAdd (FracMap.add f_pool (FracMap.add (foldEnvFrac Ω_r.env fracsEnv) (foldAbsFrac Ω_r.abs fracsOut')) ℓ)
          (cF ℓ) := by
      intro ℓ; simp only [FracMap.add_apply]; rw [hfold_c ℓ]; exact mrg_optQp_assoc3_lift _ _ _ _
    have hmemR : ∀ {B}, B ∈ Ω_r.abs ↔ (B ∈ Ω₂.abs ∨ B = A) := fun {B} => by
      simp only [Ω_r, State.pushAbs, List.mem_append, List.mem_singleton]
    have hmem₂ : ∀ {B}, B ∈ Ω₂.abs ↔ ((B ∈ Ω_l.abs ∧ B.absId ≠ A₀.absId) ∧ B.absId ≠ A₁.absId) := fun {B} => by
      simp [Ω₂, Ω₁, State.removeAbs, List.mem_filter]
      exact ⟨fun ⟨a, b, c⟩ => ⟨⟨a, c⟩, b⟩, fun ⟨⟨a, c⟩, b⟩ => ⟨a, b, c⟩⟩
    have hedges' : HandoffEdgesWF Ω_r edges := by
      intro e he
      obtain ⟨⟨P, hP, hPid⟩, ⟨C, hC, hCid, hwait⟩⟩ := hedges e he
      have hCne0 : C.absId ≠ A₀.absId := fun heq => by
        rw [list_mem_abs_eq_of_nodup_s4_lift hnd hC hmem₀ heq, hwaits₀] at hwait; cases hwait
      have hCne1 : C.absId ≠ A₁.absId := fun heq => by
        rw [list_mem_abs_eq_of_nodup_s4_lift hnd hC hmem₁ heq, hwaits₁] at hwait; cases hwait
      have hnw := hnoWaiter C hC hCne0 hCne1
      have hPne0 : P.absId ≠ A₀.absId := fun heq => hnw.1 ((hPid.symm.trans heq) ▸ hwait)
      have hPne1 : P.absId ≠ A₁.absId := fun heq => hnw.2 ((hPid.symm.trans heq) ▸ hwait)
      exact ⟨⟨P, hmemR.mpr (.inl (hmem₂.mpr ⟨⟨hP, hPne0⟩, hPne1⟩)), hPid⟩,
        ⟨C, hmemR.mpr (.inl (hmem₂.mpr ⟨⟨hC, hCne0⟩, hCne1⟩)), hCid, hwait⟩⟩
    have hedges0_nil : edgesExtraOuts (GF := GF) edges A₀.absId = [] ∧
        edgesExtraIns (GF := GF) edges A₀.absId = [] ∧
        edgesExtraShrOuts (GF := GF) edges A₀.absId = [] ∧
        edgesExtraShrIns (GF := GF) edges A₀.absId = [] := by
      have hno_0 : ∀ e ∈ edges, e.prodId ≠ A₀.absId ∧ e.consId ≠ A₀.absId := fun e he => by
        obtain ⟨⟨P, hP, hPid⟩, ⟨C, hC, hCid, hwait⟩⟩ := hedges e he
        have hCne0 : C.absId ≠ A₀.absId := fun heq => by
          rw [list_mem_abs_eq_of_nodup_s4_lift hnd hC hmem₀ heq, hwaits₀] at hwait; cases hwait
        have hCne1 : C.absId ≠ A₁.absId := fun heq => by
          rw [list_mem_abs_eq_of_nodup_s4_lift hnd hC hmem₁ heq, hwaits₁] at hwait; cases hwait
        have hnw := hnoWaiter C hC hCne0 hCne1
        exact ⟨fun heq => hnw.1 (heq ▸ hwait), fun heq => hCne0 (hCid.trans heq)⟩
      exact ⟨by dsimp only [edgesExtraOuts]; rw [List.map_eq_nil_iff, List.filter_eq_nil_iff]; exact fun e he hb => (hno_0 e he).1 (beq_iff_eq.mp hb),
             by dsimp only [edgesExtraIns]; rw [List.map_eq_nil_iff, List.filter_eq_nil_iff]; exact fun e he hb => (hno_0 e he).2 (beq_iff_eq.mp hb),
             by dsimp only [edgesExtraShrOuts]; rw [List.map_eq_nil_iff, List.filter_eq_nil_iff]; exact fun e he hb => (hno_0 e he).1 (beq_iff_eq.mp hb),
             by dsimp only [edgesExtraShrIns]; rw [List.map_eq_nil_iff, List.filter_eq_nil_iff]; exact fun e he hb => (hno_0 e he).2 (beq_iff_eq.mp hb)⟩
    have hedges1_nil : edgesExtraOuts (GF := GF) edges A₁.absId = [] ∧
        edgesExtraIns (GF := GF) edges A₁.absId = [] ∧
        edgesExtraShrOuts (GF := GF) edges A₁.absId = [] ∧
        edgesExtraShrIns (GF := GF) edges A₁.absId = [] := by
      have hno_1 : ∀ e ∈ edges, e.prodId ≠ A₁.absId ∧ e.consId ≠ A₁.absId := fun e he => by
        obtain ⟨⟨P, hP, hPid⟩, ⟨C, hC, hCid, hwait⟩⟩ := hedges e he
        have hCne0 : C.absId ≠ A₀.absId := fun heq => by
          rw [list_mem_abs_eq_of_nodup_s4_lift hnd hC hmem₀ heq, hwaits₀] at hwait; cases hwait
        have hCne1 : C.absId ≠ A₁.absId := fun heq => by
          rw [list_mem_abs_eq_of_nodup_s4_lift hnd hC hmem₁ heq, hwaits₁] at hwait; cases hwait
        have hnw := hnoWaiter C hC hCne0 hCne1
        exact ⟨fun heq => hnw.2 (heq ▸ hwait), fun heq => hCne1 (hCid.trans heq)⟩
      exact ⟨by dsimp only [edgesExtraOuts]; rw [List.map_eq_nil_iff, List.filter_eq_nil_iff]; exact fun e he hb => (hno_1 e he).1 (beq_iff_eq.mp hb),
             by dsimp only [edgesExtraIns]; rw [List.map_eq_nil_iff, List.filter_eq_nil_iff]; exact fun e he hb => (hno_1 e he).2 (beq_iff_eq.mp hb),
             by dsimp only [edgesExtraShrOuts]; rw [List.map_eq_nil_iff, List.filter_eq_nil_iff]; exact fun e he hb => (hno_1 e he).1 (beq_iff_eq.mp hb),
             by dsimp only [edgesExtraShrIns]; rw [List.map_eq_nil_iff, List.filter_eq_nil_iff]; exact fun e he hb => (hno_1 e he).2 (beq_iff_eq.mp hb)⟩
    have hedgesA_nil : edgesExtraOuts (GF := GF) edges A.absId = [] ∧
        edgesExtraIns (GF := GF) edges A.absId = [] ∧
        edgesExtraShrOuts (GF := GF) edges A.absId = [] ∧
        edgesExtraShrIns (GF := GF) edges A.absId = [] := by
      have hno_A : ∀ e ∈ edges, e.prodId ≠ A.absId ∧ e.consId ≠ A.absId := fun e he => by
        obtain ⟨⟨P, hP, hPid⟩, ⟨C, hC, hCid, hwait⟩⟩ := hedges e he
        have hCne0 : C.absId ≠ A₀.absId := fun heq => by
          rw [list_mem_abs_eq_of_nodup_s4_lift hnd hC hmem₀ heq, hwaits₀] at hwait; cases hwait
        have hCne1 : C.absId ≠ A₁.absId := fun heq => by
          rw [list_mem_abs_eq_of_nodup_s4_lift hnd hC hmem₁ heq, hwaits₁] at hwait; cases hwait
        have hnw := hnoWaiter C hC hCne0 hCne1
        have hPne0 : P.absId ≠ A₀.absId := fun heq => hnw.1 ((hPid.symm.trans heq) ▸ hwait)
        have hPne1 : P.absId ≠ A₁.absId := fun heq => hnw.2 ((hPid.symm.trans heq) ▸ hwait)
        have hP2 : P ∈ Ω₂.abs := hmem₂.mpr ⟨⟨hP, hPne0⟩, hPne1⟩
        have hC2 : C ∈ Ω₂.abs := hmem₂.mpr ⟨⟨hC, hCne0⟩, hCne1⟩
        exact ⟨fun heq => hfreshA ((hPid.trans heq) ▸ List.mem_map_of_mem hP2),
               fun heq => hfreshA ((hCid.trans heq) ▸ List.mem_map_of_mem hC2)⟩
      refine ⟨?_, ?_, ?_, ?_⟩
      · dsimp only [edgesExtraOuts]; rw [List.map_eq_nil_iff, List.filter_eq_nil_iff]
        intro e he hbeq; exact (hno_A e he).1 (beq_iff_eq.mp hbeq)
      · dsimp only [edgesExtraIns]; rw [List.map_eq_nil_iff, List.filter_eq_nil_iff]
        intro e he hbeq; exact (hno_A e he).2 (beq_iff_eq.mp hbeq)
      · dsimp only [edgesExtraShrOuts]; rw [List.map_eq_nil_iff, List.filter_eq_nil_iff]
        intro e he hbeq; exact (hno_A e he).1 (beq_iff_eq.mp hbeq)
      · dsimp only [edgesExtraShrIns]; rw [List.map_eq_nil_iff, List.filter_eq_nil_iff]
        intro e he hbeq; exact (hno_A e he).2 (beq_iff_eq.mp hbeq)
    have hcons₀_nil : A₀.consumers = [] := by
      rw [List.eq_nil_iff_forall_not_mem]
      intro cid hcid
      obtain ⟨_, hiff₀, _, hcons₀⟩ := hdag A₀ hmem₀
      rw [← hcons₀, hiff₀] at hcid
      obtain ⟨C, hC, _, hCw⟩ := hcid
      by_cases hC0 : C.absId = A₀.absId
      · rw [list_mem_abs_eq_of_nodup_s4_lift hnd hC hmem₀ hC0, hwaits₀] at hCw; cases hCw
      · by_cases hC1 : C.absId = A₁.absId
        · rw [list_mem_abs_eq_of_nodup_s4_lift hnd hC hmem₁ hC1, hwaits₁] at hCw; cases hCw
        · exact (hnoWaiter C hC hC0 hC1).1 hCw
    have hcons₁_nil : A₁.consumers = [] := by
      rw [List.eq_nil_iff_forall_not_mem]
      intro cid hcid
      obtain ⟨_, hiff₁, _, hcons₁⟩ := hdag A₁ hmem₁
      rw [← hcons₁, hiff₁] at hcid
      obtain ⟨C, hC, _, hCw⟩ := hcid
      by_cases hC0 : C.absId = A₀.absId
      · rw [list_mem_abs_eq_of_nodup_s4_lift hnd hC hmem₀ hC0, hwaits₀] at hCw; cases hCw
      · by_cases hC1 : C.absId = A₁.absId
        · rw [list_mem_abs_eq_of_nodup_s4_lift hnd hC hmem₁ hC1, hwaits₁] at hCw; cases hCw
        · exact (hnoWaiter C hC hC0 hC1).2 hCw
    have hedgeOut₀_nil : A₀.edgeOutTys = [] :=
      List.map_eq_nil_iff.mp hcons₀_nil
    have hedgeOut₁_nil : A₁.edgeOutTys = [] :=
      List.map_eq_nil_iff.mp hcons₁_nil
    have hedgeOutA_nil : A.edgeOutTys = [] :=
      MergeAbs.edgeOutTys_nil_lift4 hm0 hedgeOut₀_nil hedgeOut₁_nil
    have hctx₀ : ctx.childTys A₀.absId = [] := by
      simp [NestedResCtx.childTys, (hdag A₀ hmem₀).2.2.2, hcons₀_nil]
    have hctx₁ : ctx.childTys A₁.absId = [] := by
      simp [NestedResCtx.childTys, (hdag A₁ hmem₁).2.2.2, hcons₁_nil]
    have hdom_extract : ∀ B f q,
        OwnAbsEntryNested (GF := GF) γt M L S S_sym ρ ctx q f B [] [] [] [] ⊢
          OwnAbsEntryNested γt M L S S_sym ρ ctx q f B [] [] [] [] ∗
          ⌜(∀ ℓ, (q ℓ).isSome = Bool.true → B.containsLoanShr ℓ = Bool.true) ∧
           (∀ ℓ, (f ℓ).isSome = B.containsTopBorrowShrRes ℓ)⌝ := fun _ _ _ =>
      OwnAbsEntryNested.extract_dom
    irevert HA₀ HA₁
    rw [hedges0_nil.1, hedges0_nil.2.1, hedges0_nil.2.2.1, hedges0_nil.2.2.2,
        hedges1_nil.1, hedges1_nil.2.1, hedges1_nil.2.2.1, hedges1_nil.2.2.2]
    iintro HA₀ HA₁
    icases hdom_extract A₀ (fracsOut A₀.absId) (fracsReq A₀.absId) $$ HA₀ with ⟨HA₀, %hdom₀⟩
    icases hdom_extract A₁ (fracsOut A₁.absId) (fracsReq A₁.absId) $$ HA₁ with ⟨HA₁, %hdom₁⟩
    ihave HA : OwnAbsEntryNested (GF := GF) γt M L S S_sym ρ' ctx'
        (fracsReq' A.absId) (fracsOut' A.absId) A
        (edgesExtraOuts edges A.absId) (edgesExtraIns edges A.absId)
        (edgesExtraShrOuts edges A.absId) (edgesExtraShrIns edges A.absId) $$ [HA₀ HA₁]
    · simp only [fracsReq', fracsOut', beq_self_eq_true, ↓reduceIte]
      rw [hedgesA_nil.1, hedgesA_nil.2.1, hedgesA_nil.2.2.1, hedgesA_nil.2.2.2]
      ihave Hwand1 : OwnAbsEntryNested (GF := GF) γt M L S S_sym ρ ctx (fracsReq A₁.absId) (fracsOut A₁.absId) A₁ [] [] [] [] -∗
          OwnAbsEntryNested (GF := GF) γt M L S S_sym ρ' ctx'
            (FracMap.add (fun ℓ => optQpSub (fracsReq A₀.absId ℓ) (cF ℓ)) (fracsReq A₁.absId))
            (FracMap.add (fracsOut A₀.absId) keepF) A [] [] [] [] $$ [HA₀]
      · iapply (ownAbsEntryNested_mergeAbs_lift hm0 hget₀ hget₁ hnoUncanc hnoUncancProj hdisjProjBorrows
          huniqProjCancel
          (List.nodup_append.mp (hwf.projWF.inSlotNodup A₀ hmem₀)).2.1
          (List.nodup_append.mp (hwf.projWF.inSlotNodup A₁ hmem₁)).2.1
          (List.nodup_append.mp (hwf.projWF.outSlotNodup A₀ hmem₀)).2.1
          (List.nodup_append.mp (hwf.projWF.outSlotNodup A₁ hmem₁)).2.1
          (hwf.projWF.mergeAbs_disj_projLoansData hmem₀ hmem₁ hne)
          hnd_lm₀ hnd_lm₁ hdisj_lm hnd_bm₀ hnd_bm₁ hdisj_bm
          hwaits₀ hwaits₁ hnoPending₀ hnoPending₁ hctx₀ hctx₁)
        iexact HA₀
      iapply Hwand1; iexact HA₁
    obtain ⟨canc, lm₀_rem, bm₁_rem, hp_lm0, hp_lmA, hp_bm1, hp_bmA, _, hcb₂, hcb₃, _⟩ :=
      MergeAbs.slot_decomp_lift hm0
    obtain ⟨_, _, htop₃⟩ := MergeAbs.topBorrowShrRes_decomp_lift hm0
    have hwaits_A : A.waitsOn = [] := MergeAbs.waitsOn_nil_lift hm0 hwaits₀ hwaits₁
    have hchild_A : A.childOutTys = [] := MergeAbs.childOutTys_nil_lift4 hm0 hchild₀ hchild₁
    have hcF : ∀ ℓ, (cF ℓ).isSome = Bool.true → A₀.containsLoanShr ℓ = Bool.true := fun ℓ hs => by
      simp only [cF] at hs; split at hs
      · simp at hs
      · rename_i hA; rw [hdom₁.2 ℓ] at hs; exact htop₃ ℓ hs (Bool.eq_false_iff.mpr hA)
    have hcF_none : ∀ ℓ, A₀.containsLoanShr ℓ = Bool.false → cF ℓ = none := fun ℓ h =>
      Option.not_isSome_iff_eq_none.mp (fun hs => by rw [hcF ℓ (by simpa using hs)] at h; cases h)
    have hreq_none : ∀ {B : RegionAbs} {fr : FracMap},
        (∀ ℓ, (fr ℓ).isSome = Bool.true → B.containsLoanShr ℓ = Bool.true) →
        ∀ ℓ, B.containsLoanShr ℓ = Bool.false → fr ℓ = none := fun hd ℓ h =>
      Option.not_isSome_iff_eq_none.mp (fun hs => by rw [hd ℓ (by simpa using hs)] at h; cases h)
    have hcl_imp : ∀ ℓ, Ω_r.containsLoanShr ℓ → Ω_l.containsLoanShr ℓ := by
      rintro ℓ (h | ⟨B, hB, hc⟩)
      · exact .inl h
      · rcases hmemR.mp hB with hB2 | rfl
        · exact .inr ⟨B, (hmem₂.mp hB2).1.1, hc⟩
        · rcases MergeAbs.containsLoanShr_imp hm0 hc with h0 | h1
          · exact .inr ⟨A₀, hmem₀, h0⟩
          · exact .inr ⟨A₁, hmem₁, h1⟩
    have hcbr_imp : ∀ ℓ, Ω_l.containsBorrowShrRes ℓ → ¬ Ω_l.containsLoanShr ℓ → Ω_r.containsBorrowShrRes ℓ := by
      rintro ℓ (h | ⟨B, hB, hc⟩) hns
      · exact .inl h
      · by_cases h0 : B.absId = A₀.absId
        · rw [list_mem_abs_eq_of_nodup_s4_lift hnd hB hmem₀ h0] at hc
          exact .inr ⟨A, hmemR.mpr (.inr rfl), hcb₂ ℓ hc⟩
        · by_cases h1 : B.absId = A₁.absId
          · rw [list_mem_abs_eq_of_nodup_s4_lift hnd hB hmem₁ h1] at hc
            cases hA : A.containsBorrowShrRes ℓ
            · exact absurd (.inr ⟨A₀, hmem₀, hcb₃ ℓ hc hA⟩) hns
            · exact .inr ⟨A, hmemR.mpr (.inr rfl), hA⟩
          · exact .inr ⟨B, hmemR.mpr (.inl (hmem₂.mpr ⟨⟨hB, h0⟩, h1⟩)), hc⟩
    have hclm_imp : ∀ ℓ, Ω_r.containsLoanMut ℓ → Ω_l.containsLoanMut ℓ := by
      rintro ℓ (h | ⟨B, hB, hc⟩)
      · exact .inl h
      · rcases hmemR.mp hB with hB2 | rfl
        · exact .inr ⟨B, (hmem₂.mp hB2).1.1, hc⟩
        · rcases MergeAbs.containsLoanMut_imp hm0 hc with h0 | h1
          · exact .inr ⟨A₀, hmem₀, h0⟩
          · exact .inr ⟨A₁, hmem₁, h1⟩
    have hcl_pin : ∀ ℓ, Ω_l.containsLoan ℓ → ¬ Ω_l.containsLoanShr ℓ → ¬ Ω_l.containsLoanMut ℓ →
        Ω_r.containsLoan ℓ := by
      rintro ℓ (h | ⟨B, hB, hc⟩) hns hnm
      · exact .inl h
      · have hnls₀ : A₀.containsLoanShr ℓ = Bool.false :=
          Bool.eq_false_iff.mpr fun h => hns (.inr ⟨A₀, hmem₀, h⟩)
        have hnlm₀ : A₀.containsLoanMut ℓ = Bool.false :=
          Bool.eq_false_iff.mpr fun h => hnm (.inr ⟨A₀, hmem₀, h⟩)
        have hpart := (regionAbs_containsLoan_iff_parts_lift B ℓ).mp hc
        have hbor : B.containsBorrowShrRes ℓ = Bool.true ∨ B.containsBorrowMut ℓ = Bool.true ∨
            B.containsProjsLoan ℓ = Bool.true := by
          rcases hpart with h1 | h2 | h3 | h4 | h5
          · exact absurd (.inr ⟨B, hB, h1⟩) hns
          · exact .inl h2
          · exact absurd (.inr ⟨B, hB, h3⟩) hnm
          · exact .inr (.inl h4)
          · exact .inr (.inr h5)
        have hext := MergeAbs.merge_ext_props_lift hm0 hnlm₀ hnls₀
        by_cases h0 : B.absId = A₀.absId
        · rw [list_mem_abs_eq_of_nodup_s4_lift hnd hB hmem₀ h0] at hbor
          refine .inr ⟨A, hmemR.mpr (.inr rfl), (regionAbs_containsLoan_iff_parts_lift A ℓ).mpr ?_⟩
          rcases hbor with h2 | h4 | h5
          · exact .inr (.inl (hext.2.2 (.inl h2)))
          · exact .inr (.inr (.inr (.inl (hext.2.1 (.inl h4)))))
          · exact .inr (.inr (.inr (.inr (mrg_containsProjsLoan_imp_lift hm0 (.inl h5)))))
        · by_cases h1 : B.absId = A₁.absId
          · rw [list_mem_abs_eq_of_nodup_s4_lift hnd hB hmem₁ h1] at hbor
            refine .inr ⟨A, hmemR.mpr (.inr rfl), (regionAbs_containsLoan_iff_parts_lift A ℓ).mpr ?_⟩
            rcases hbor with h2 | h4 | h5
            · exact .inr (.inl (hext.2.2 (.inr h2)))
            · exact .inr (.inr (.inr (.inl (hext.2.1 (.inr h4)))))
            · exact .inr (.inr (.inr (.inr (mrg_containsProjsLoan_imp_lift hm0 (.inr h5)))))
          · exact .inr ⟨B, hmemR.mpr (.inl (hmem₂.mpr ⟨⟨hB, h0⟩, h1⟩)), hc⟩
    have hsb_perm : (stateValSymBs Ω_r).Perm (stateValSymBs Ω_l) := by
      have hp0 := absValSymBs_removeAbs hmem₀ hnd
      have hp1 := absValSymBs_removeAbs hmem₁' hnd₁
      have hpA := MergeAbs.vals_symBs_perm_lift hm0
      have habs_perm : (Ω_r.abs.flatMap fun B => B.vals.flatMap valAllSymBs).Perm
          (Ω_l.abs.flatMap fun B => B.vals.flatMap valAllSymBs) := by
        change ((Ω₂.abs ++ [A]).flatMap fun B => B.vals.flatMap valAllSymBs).Perm _
        rw [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
        refine ((List.perm_append_comm).trans ?_).trans hp0.symm
        exact (hpA.append_right _).trans (by rw [List.append_assoc]; exact hp1.symm.append_left _)
      exact habs_perm.append_left _
    have hproj_some' : ∀ B ∈ Ω_r.abs, ∀ p ∈ B.projs, p.isPending = Bool.false →
        ∃ sr, S_sym p.symId = some sr ∧
          (p.ty.hasShrBorrows = Bool.false → ShrSpineOK p.ty sr.lv = Bool.true) := by
      intro B hB p hp hnp
      rcases hmemR.mp hB with hB2 | rfl
      · exact hproj_some B (hmem₂.mp hB2).1.1 p hp hnp
      · rcases MergeAbs.projs_mem_imp_lift hm0 hp with hp0 | hp1
        · exact hproj_some A₀ hmem₀ p hp0 hnp
        · exact hproj_some A₁ hmem₁ p hp1 hnp
    unfold OwnStateNestedBaseFrameAt
    iexists L, S, S_sym, uMap, fracsEnv, loanFracsEnv, fracsReq', fracsOut', f_pool, ls_pool
    isplitl []
    · ipureintro
      intro σ sr hs
      obtain ⟨⟨B, hB, τ, R, hp⟩, hnopl, hnv, hS⟩ := hpin σ sr hs
      obtain ⟨canc', uncanc₀, uncanc₁, hp₀, hp₁, hpA, hspec⟩ := mergeAbs_proj_partition hm0
      have hex : ∃ B' ∈ Ω_r.abs, ∃ τ' R', AbsProj.projBorrows σ τ' R' ∈ B'.projs := by
        by_cases h0 : B.absId = A₀.absId
        · rw [list_mem_abs_eq_of_nodup_s4_lift hnd hB hmem₀ h0] at hp
          rcases List.mem_append.mp (hp₀.subset hp) with hc | hu
          · rcases List.mem_map.mp hc with ⟨⟨p₀, p₁⟩, hcm, hpe⟩
            obtain ⟨σ', τ₀, R₀, τ₁, R₁, hceq, _⟩ := hspec _ hcm
            rw [hceq] at hpe; cases hpe
          · exact ⟨A, hmemR.mpr (.inr rfl), τ, R, hpA.symm.subset (List.mem_append_left _ hu)⟩
        · by_cases h1 : B.absId = A₁.absId
          · rw [list_mem_abs_eq_of_nodup_s4_lift hnd hB hmem₁ h1] at hp
            rcases List.mem_append.mp (hp₁.subset hp) with hc | hu
            · rcases List.mem_map.mp hc with ⟨⟨p₀, p₁⟩, hcm, hpe⟩
              obtain ⟨σ', τ₀, R₀, τ₁, R₁, hceq, _⟩ := hspec _ hcm
              rw [hceq] at hpe; dsimp only at hpe; cases hpe
              have hp_l : AbsProj.projLoans σ τ₀ R₀ ∈ A₀.projs :=
                hp₀.symm.subset (List.mem_append_left _ (List.mem_map.mpr ⟨_, hcm, by cases hceq; simp⟩))
              exact absurd rfl (hnopl A₀ hmem₀ (.projLoans σ τ₀ R₀) hp_l rfl)
            · exact ⟨A, hmemR.mpr (.inr rfl), τ, R, hpA.symm.subset (List.mem_append_right _ hu)⟩
          · exact ⟨B, hmemR.mpr (.inl (hmem₂.mpr ⟨⟨hB, h0⟩, h1⟩)), τ, R, hp⟩
      refine ⟨hex, ?_, fun hc => ?_, hS⟩
      · intro C hC p hpc hpl
        rcases hmemR.mp hC with hC2 | rfl
        · exact hnopl C (hmem₂.mp hC2).1.1 p hpc hpl
        · rcases MergeAbs.projs_mem_imp_lift hm0 hpc with hp' | hp'
          · exact hnopl A₀ hmem₀ p hp' hpl
          · exact hnopl A₁ hmem₁ p hp' hpl
      · apply hnv
        rcases hc with ⟨id, w, hg, hcw⟩ | ⟨C, hC, hcw⟩
        · exact .inl ⟨id, w, hg, hcw⟩
        · rcases hmemR.mp hC with hC2 | rfl
          · exact .inr ⟨C, (hmem₂.mp hC2).1.1, hcw⟩
          · simp only [RegionAbs.containsValsSym, List.any_eq_true] at hcw
            rcases hcw with ⟨w, hw, hcw⟩
            rcases MergeAbs.vals_mem_imp_lift hm0 w hw with h0 | h1
            · exact .inr ⟨A₀, hmem₀, List.any_eq_true.mpr ⟨w, h0, hcw⟩⟩
            · exact .inr ⟨A₁, hmem₁, List.any_eq_true.mpr ⟨w, h1, hcw⟩⟩
    unfold OwnStateNested
    iexists edges
    isplitl []
    · ipureintro
      refine ⟨⟨hwf'.wf.allUniqueAbs, (hsb_perm.nodup_iff.mpr hsb_nd),
        (fun σ hm => hsb_some σ (hsb_perm.mem_iff.mp hm)), hproj_some',
        hls, hcov, fun ℓ h => hpool_res ℓ (hcl_imp ℓ h),
        ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, hedges'⟩
      · intro ℓ h
        have hcn : cF ℓ = none := hcF_none ℓ (Bool.eq_false_iff.mpr fun h0 =>
          mrg_abs_loanShr_not_env_lift hwf.uniqueLoanShr hmem₀ h0 h)
        have := hshr_e ℓ h; rw [hFt ℓ, hcn, optQpAdd_none_right] at this; exact this
      · intro ℓ B hB hc
        rcases hmemR.mp hB with hB2 | rfl
        · have hneA : B.absId ≠ A.absId := fun he => hfreshA (he ▸ List.mem_map_of_mem hB2)
          simp only [fracsReq', beq_false_of_ne hneA, Bool.false_eq_true, ↓reduceIte]
          have hB0 := (hmem₂.mp hB2).1.1
          have hneB0 : A₀.absId ≠ B.absId := fun he => (hmem₂.mp hB2).1.2 he.symm
          have hcn : cF ℓ = none :=
            hcF_none ℓ (Bool.eq_false_iff.mpr fun h0 => by
              rw [mrg_abs_loanShr_unique_lift hwf.uniqueLoanShr hmem₀ hB0 hneB0 h0] at hc; cases hc)
          have := hshr_a ℓ B hB0 hc; rw [hFt ℓ, hcn, optQpAdd_none_right] at this; exact this
        · simp only [fracsReq', beq_self_eq_true, ↓reduceIte, FracMap.add_apply]
          rcases MergeAbs.containsLoanShr_imp hm0 hc with h0 | h1
          · have h1n := mrg_abs_loanShr_unique_lift hwf.uniqueLoanShr hmem₀ hmem₁ hne h0
            rw [hreq_none hdom₁.1 ℓ h1n, optQpAdd_none_right]
            have h00 := hshr_a ℓ A₀ hmem₀ h0; rw [hFt ℓ] at h00
            exact optQpLe_optQpSub h00
          · have h0n := mrg_abs_loanShr_unique_lift hwf.uniqueLoanShr hmem₁ hmem₀ (Ne.symm hne) h1
            have hcn : cF ℓ = none := hcF_none ℓ h0n
            rw [hreq_none hdom₀.1 ℓ h0n, hcn, optQpSub_none_left, optQpAdd_none_left]
            have h11 := hshr_a ℓ A₁ hmem₁ h1; rw [hFt ℓ, hcn, optQpAdd_none_right] at h11
            exact h11
      · intro ℓ q hq; obtain ⟨hbor, hnoc, hft⟩ := hqt ℓ q hq
        have hcn : cF ℓ = none := hcF_none ℓ (Bool.eq_false_iff.mpr fun h => hnoc (.inr ⟨A₀, hmem₀, h⟩))
        refine ⟨hcbr_imp ℓ hbor hnoc, fun hc => hnoc (hcl_imp ℓ hc), ?_⟩
        rw [hFt ℓ, hcn, optQpAdd_none_right] at hft; exact hft
      · intro ℓ hs; exact hS ℓ (by rw [hFt ℓ, mrg_optQpAdd_isSome, hs, Bool.true_or])
      · intro ℓ v_shr hf
        obtain ⟨u_pl, hv_s, hSℓ, hns, hmv⟩ := hval ℓ v_shr ((hfind_st ℓ).symm.trans hf)
        exact ⟨u_pl, hv_s, hSℓ, hns, hmv.congr_env fun σ _ => (hρ_sym σ).symm⟩
      · exact (hagree.congr_env (fun σ _ => (hρ_sym σ).symm)).congr_state
          (fun ℓ _ _ => hfind_st ℓ) (fun ℓ _ => hfind_st ℓ)
      · intro ℓ ℓ_pl hLe
        obtain ⟨hcl, hnshr, hnmut, hLeq⟩ := hL_ext ℓ ℓ_pl hLe
        exact ⟨hcl_pin ℓ hcl hnshr hnmut, fun hc => hnshr (hcl_imp ℓ hc), fun hc => hnmut (hclm_imp ℓ hc), hLeq⟩
      · exact hS_ext
      · intro P hP
        rcases hmemR.mp hP with hP2 | hPA
        · have hP₀ : P ∈ Ω_l.abs := (hmem₂.mp hP2).1.1
          have hneA : P.absId ≠ A.absId := fun he => hfreshA (he ▸ List.mem_map_of_mem hP2)
          obtain ⟨hc_nd, hc_iff, he_eq, hc_eq⟩ := hdag P hP₀
          refine ⟨by simp only [ctx', beq_false_of_ne hneA, Bool.false_eq_true, ↓reduceIte]; exact hc_nd,
            ?_,
            fun cid => by simp only [ctx', beq_false_of_ne hneA, Bool.false_eq_true, ↓reduceIte]; exact he_eq cid,
            by simp only [ctx', beq_false_of_ne hneA, Bool.false_eq_true, ↓reduceIte]; exact hc_eq⟩
          intro cid
          simp only [ctx', beq_false_of_ne hneA, Bool.false_eq_true, ↓reduceIte, hc_iff]
          constructor
          · rintro ⟨C, hC, hCid, hCw⟩
            have hCne0 : C.absId ≠ A₀.absId := fun heq => by
              rw [list_mem_abs_eq_of_nodup_s4_lift hnd hC hmem₀ heq, hwaits₀] at hCw; cases hCw
            have hCne1 : C.absId ≠ A₁.absId := fun heq => by
              rw [list_mem_abs_eq_of_nodup_s4_lift hnd hC hmem₁ heq, hwaits₁] at hCw; cases hCw
            exact ⟨C, hmemR.mpr (.inl (hmem₂.mpr ⟨⟨hC, hCne0⟩, hCne1⟩)), hCid, hCw⟩
          · rintro ⟨C, hC, hCid, hCw⟩
            rcases hmemR.mp hC with hC2 | rfl
            · exact ⟨C, (hmem₂.mp hC2).1.1, hCid, hCw⟩
            · rw [hwaits_A] at hCw; cases hCw
        · rw [hPA]
          refine ⟨by simp [ctx'], ?_, ?_, ?_⟩
          · intro cid
            simp only [ctx', beq_self_eq_true, ↓reduceIte, List.not_mem_nil, false_iff]
            rintro ⟨C, hC, _, hCw⟩
            rcases hmemR.mp hC with hC2 | hCA
            · have hC₀ := hmem₂.mp hC2
              obtain ⟨D, hD, hDid⟩ := hwf.waitsOnWF.targets_exist C hC₀.1.1 A.absId hCw
              by_cases hD0 : D.absId = A₀.absId
              · exact (hnoWaiter C hC₀.1.1 hC₀.1.2 hC₀.2).1 ((hDid.symm.trans hD0) ▸ hCw)
              · by_cases hD1 : D.absId = A₁.absId
                · exact (hnoWaiter C hC₀.1.1 hC₀.1.2 hC₀.2).2 ((hDid.symm.trans hD1) ▸ hCw)
                · exact hfreshAbs ⟨D, hmem₂.mpr ⟨⟨hD, hD0⟩, hD1⟩, hDid⟩
            · rw [hCA, hwaits_A] at hCw; cases hCw
          · intro cid
            simp [ctx', RegionAbs.edgeOutTysFor, hedgeOutA_nil]
          · simp [ctx', RegionAbs.consumers, hedgeOutA_nil]
    · isplitl [Henv]
      · dsimp only [State.pushAbs, State.removeAbs]
        iapply (BI.BigSepM.bigSepM_mono (M := StateF) fun {id v} _ => ?_) $$ Henv
        exact OwnIdEntry.congr_env (fun _ => rfl) fun σ _ => (hρ_sym σ).symm
      isplitl [Hrest HA]
      · dsimp only [Ω_r, State.pushAbs]
        iapply (OwnAbsListNested.pushAbs Ω₂.abs A (edgesExtraOuts edges) (edgesExtraIns edges)
            (edgesExtraShrOuts edges) (edgesExtraShrIns edges)).2
        isplitl [Hrest]
        · have hno_wait_A : ∀ B ∈ Ω₂.abs, B.absId ≠ A.absId ∧ A.absId ∉ B.waitsOn := fun B hB => by
            refine ⟨fun he => hfreshA (he ▸ List.mem_map_of_mem hB), fun hmem_w => ?_⟩
            have hB₀ := hmem₂.mp hB
            obtain ⟨D, hD, hDid⟩ := hwf.waitsOnWF.targets_exist B hB₀.1.1 A.absId hmem_w
            by_cases hD0 : D.absId = A₀.absId
            · exact (hnoWaiter B hB₀.1.1 hB₀.1.2 hB₀.2).1 ((hDid.symm.trans hD0) ▸ hmem_w)
            · by_cases hD1 : D.absId = A₁.absId
              · exact (hnoWaiter B hB₀.1.1 hB₀.1.2 hB₀.2).2 ((hDid.symm.trans hD1) ▸ hmem_w)
              · exact hfreshAbs ⟨D, hmem₂.mpr ⟨⟨hD, hD0⟩, hD1⟩, hDid⟩
          ihave Hrest' : OwnAbsListNested (GF := GF) γt M L S S_sym ρ ctx' fracsReq fracsOut Ω₂.abs
              (edgesExtraOuts edges) (edgesExtraIns edges)
              (edgesExtraShrOuts edges) (edgesExtraShrIns edges) $$ [Hrest]
          · iapply (OwnAbsListNested.congr_ctx_fresh hno_wait_A)
            dsimp only [Ω₂, State.removeAbs]; iexact Hrest
          iapply (OwnAbsListNested.congr_fracs
            (fracsReq := fracsReq) (fracsOut := fracsOut)
            (fun B hB => by
              have hne_B : B.absId ≠ A.absId := fun he => hfreshA (he ▸ List.mem_map_of_mem hB)
              simp [fracsReq', hne_B])
            (fun B hB => by
              have hne_B : B.absId ≠ A.absId := fun he => hfreshA (he ▸ List.mem_map_of_mem hB)
              simp [fracsOut', hne_B]))
          dsimp only [OwnAbsListNested]
          iapply (BI.BigSepL.bigSepL_mono fun {k B} hB => ?_) $$ Hrest'
          have hB' : B ∈ Ω₂.abs := List.mem_of_getElem? hB
          have hne_B : B.absId ≠ A.absId := fun he => hfreshA (he ▸ List.mem_map_of_mem hB')
          exact OwnAbsEntryNested.congr_env (by simp [ρ', SemEnv.getBack, SemEnv.setBack, hne_B])
        · iexact HA
      · isplitl [Hpool]
        · iexact Hpool
        · iapply (symRawShrBagOf_perm hsb_perm).mpr; iexact Hsb
  · iexact Hwp

end NestedMergeAbs

end LeanDev.LLBCSharp.IrisWP
