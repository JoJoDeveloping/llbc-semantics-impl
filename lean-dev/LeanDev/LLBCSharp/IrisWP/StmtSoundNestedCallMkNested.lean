import LeanDev.LLBCSharp.IrisWP.StmtSoundNestedCallTop
import LeanDev.LLBCSharp.IrisWP.StmtSoundNestedDriver
import LeanDev.LLBCSharp.IrisWP.StmtSoundNestedCallFront

/-!
# Stage 1b `InstSig.mkNested` Call Soundness (`StmtSoundNestedCallMkNested`)

Completes the `InstSig.mkNested` (nested-callee) branch of `StmtSoundNestedDriver.CallNestedSoundProp`:
1. Pure `mkNested` helpers: `branchPostSingleNested_to_BranchPostNested`,
   `inBorLoans` borrow-ownership & `PendingProjWF` disjointness, `callNestedCtxExt`
   `hctx_old` / `hctx_slot` / `loanChildSlot?` preservation, `newEdges` WF/freshness,
   and `bindCallBacks` / `hasMutSignature` alignment.
2. `call_nested_post_assign` assembling `callArgsNested_extract`,
   `RetOutBundleNested.exists_of_projOutputNested`, `mkNested_rs_to_ownAbsList_finish`,
   and `call_post_assign_core`.
3. Top-level `stmt_callSymbolic_mkNested_sound` discharging `StmtGoalNested` for any
   `InstSig.mkNested` call under `wellShapedNested2Sig`, `retNestedChildMatchesErase`,
   `nestedArgMutOrderOk`, and `pureShrM`.
-/

namespace LeanDev.LLBCSharp.IrisWP

open _root_.Iris _root_.Iris.Std _root_.Iris.Algebra _root_.Iris.BI
open _root_.Iris.ProofMode
open LeanDev.LLBCSharp

/-! ## Section 1: Pure `mkNested` & `callNestedCtxExt` Helpers -/

section MkNestedHelpers

variable {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
  {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]

theorem branchPostSingleNested_to_BranchPostNested {R : Type}
    (CtxWF : NestedResCtx GF → Prop)
    {γt : LLBC.ThreadId} {E : CoPset} {bMap : Var → Option PL.BlockId}
    {qTargets : FracMap} {L_ext : Loan → Option LLBC.Loan} {S_ext : ShrCtx} {S_sym_ext : SymCtx}
    {Ω_fin : State} {k : ContITree Eff R}
    {Φ_panic : IProp GF} {Ψ : R → IProp GF} {w : PL.Iris.RtVal} :
    branchPostSingleNested CtxWF γt E bMap qTargets L_ext S_ext S_sym_ext Ω_fin k Φ_panic Ψ w ⊢
      BranchPostNested CtxWF γt E bMap qTargets L_ext S_ext S_sym_ext
        [(.unit, Ω_fin)] [k] Φ_panic Ψ w := by
  dsimp only [branchPostSingleNested, BranchPostNested]
  iintro H
  icases H with (⟨%hw, Hpan⟩ | ⟨%ρ', %ctx', ⟨%hw, %hwf, %hctx⟩, Hfr, Hwp⟩)
  · ileft; isplitl []; · ipureintro; exact hw
    · iexact Hpan
  · iright
    iexists 0, (by simp), (by simp), ρ', ctx'
    dsimp only [List.getElem_cons_zero]
    isplitl []
    · ipureintro; refine ⟨hw, by simp, hwf, hctx⟩
    · iframe Hfr Hwp

omit hlc [LLBC.Iris.LLBCGS hlc GF] Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem val_containsLoan_of_mem_flattenProjInput {ℓ : Loan} :
    ∀ {v w : Val}, w ∈ v.flattenProjInput → w.containsLoan ℓ = Bool.true →
      v.containsLoan ℓ = Bool.true := by
  intro v
  induction v with
  | pair v₀ v₁ ih₀ ih₁ =>
    intro w hm hc
    simp only [Val.flattenProjInput, List.mem_append] at hm
    simp only [Val.containsLoan, Bool.or_eq_true]
    exact hm.elim (fun h => .inl (ih₀ h hc)) (fun h => .inr (ih₁ h hc))
  | ignored _ =>
    intro w hm _
    simp only [Val.flattenProjInput, List.not_mem_nil] at hm
  | lit _ | rawPtr _ _ _ | bot _ | left _ _ | right _ _ | loanMut _ _ | loanShr _ _
  | borrowMut _ _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | symB _ _ =>
    intro w hm hc
    simp only [Val.flattenProjInput, List.mem_singleton] at hm
    subst hm; exact hc

omit hlc [LLBC.Iris.LLBCGS hlc GF] Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem projInput_hasMutBorrows_false_no_mut {Ω : State} {r : RegionVar} :
    ∀ {v : Val} {τ : Ty} {vals : List Val} {projs : List AbsProj},
      ProjInput Ω r v τ vals projs →
      τ.hasMutBorrows = Bool.false →
      vals.flatMap activeBorrowMutTys = [] ∧
      (∀ w ∈ vals, ∀ ℓ, w.countBorrowMut ℓ = 0) ∧
      projs.filterMap AbsProj.projBorrowsSlotData? = []
  | _, _, _, _, .ignore _, _ => ⟨rfl, (fun _ hw => by cases hw), rfl⟩
  | _, .pair τ₀ τ₁, _, _, .pair h₀ h₁, hm => by
    simp only [Ty.hasMutBorrows, Bool.or_eq_false_iff] at hm
    have ⟨hv0, hc0, hp0⟩ := projInput_hasMutBorrows_false_no_mut h₀ hm.1
    have ⟨hv1, hc1, hp1⟩ := projInput_hasMutBorrows_false_no_mut h₁ hm.2
    refine ⟨by simp [hv0, hv1], fun w hw ℓ => ?_, by simp [hp0, hp1]⟩
    rcases List.mem_append.mp hw with h | h
    · exact hc0 w h ℓ
    · exact hc1 w h ℓ
  | _, .sum τ₀ τ₁, _, _, .sumLeft hinner _ _, hm => by
    simp only [Ty.hasMutBorrows, Bool.or_eq_false_iff] at hm
    exact projInput_hasMutBorrows_false_no_mut hinner hm.1
  | _, .sum τ₀ τ₁, _, _, .sumRight hinner _ _, hm => by
    simp only [Ty.hasMutBorrows, Bool.or_eq_false_iff] at hm
    exact projInput_hasMutBorrows_false_no_mut hinner hm.2
  | _, _, _, _, .shared _, _ =>
    ⟨rfl, fun w hw _ => by simp only [List.mem_singleton] at hw; subst hw; rfl, rfl⟩
  | _, _, _, _, .sharedOpaque _ _ _ _ _, _ =>
    ⟨by split <;> rfl, fun w hw _ => by split at hw <;> simp only [List.mem_singleton, List.not_mem_nil] at hw; subst hw; rfl, rfl⟩
  | _, _, _, _, .sharedNested _ hunf _ _ hinner, _ => by
    have ⟨hvi, hci, hpi⟩ := projInput_hasMutBorrows_false_no_mut hinner (Ty.canUnfoldShared_hasMutBorrows_false hunf)
    refine ⟨by rw [List.flatMap_append, hvi]; split <;> rfl, fun w hw ℓ => ?_, hpi⟩
    rcases List.mem_append.mp hw with hw_l | hw_in
    · split at hw_l <;> simp only [List.mem_singleton, List.not_mem_nil] at hw_l
      subst hw_l; rfl
    · exact hci w hw_in ℓ
  | _, _, _, _, .mut _, hm => by simp [Ty.hasMutBorrows] at hm
  | _, τ, _, _, .symProj _ _ _ _ _, hm =>
    ⟨rfl, (fun _ hw => by cases hw), by
      simp [AbsProj.projBorrowsSlotData?, giveBackDataTy?_singleton_eq_none_of_hasMutBorrows_false r hm]⟩

omit hlc [LLBC.Iris.LLBCGS hlc GF] Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem projInputNested_bor_dir_or_pipe_containsBorrowMut {Ω : State} {r : RegionVar} :
    ∀ {allowAny : Bool} {v : Val} {τ : Ty} {dir nest : List Val} {projs pipe : List AbsProj},
      ProjInputNested Ω r allowAny v τ dir nest projs pipe →
      ∀ {ℓ : Loan},
        ((∃ p ∈ dir.flatMap activeBorrowMutTys, p.1 = ℓ) ∨
          (∃ p ∈ pipe, ∃ τ_p R, p = .pendingProjLoans ℓ τ_p R)) →
        1 ≤ v.countBorrowMut ℓ := by
  intro allowAny v τ dir nest projs pipe hpi ℓ hmem
  induction hpi with
  | base h =>
    rcases hmem with ⟨p, hp, rfl⟩ | ⟨_, hp, _⟩
    · induction h with
      | ignore _ | shared _ | symProj _ _ _ _ _ => simp [activeBorrowMutTys] at hp
      | sharedOpaque _ _ _ _ _ =>
        split at hp <;> simp [activeBorrowMutTys] at hp
      | sharedNested _ hunf _ _ hinner _ =>
        rw [List.flatMap_append, List.mem_append] at hp
        rcases hp with hl | hin
        · split at hl <;> simp [activeBorrowMutTys] at hl
        · rw [(projInput_hasMutBorrows_false_no_mut hinner (Ty.canUnfoldShared_hasMutBorrows_false hunf)).1] at hin
          cases hin
      | «mut» _ =>
        simp only [activeBorrowMutTys, List.flatMap_cons, List.flatMap_nil, List.append_nil,
          List.mem_singleton] at hp
        rcases hp with ⟨rfl, _⟩; simp [Val.countBorrowMut]
      | pair _ _ ih₀ ih₁ =>
        simp only [List.flatMap_append, List.mem_append] at hp
        rcases hp with h0 | h1
        · have := ih₀ h0; simp only [Val.countBorrowMut]; omega
        · have := ih₁ h1; simp only [Val.countBorrowMut]; omega
      | sumLeft _ _ _ ih =>
        have := ih hp; simp only [Val.countBorrowMut]; exact this
      | sumRight _ _ _ ih =>
        have := ih hp; simp only [Val.countBorrowMut]; exact this
    · cases hp
  | pair _ _ ih₀ ih₁ =>
    rcases hmem with ⟨p, hp, hpeq⟩ | ⟨q, hq, τ_p, R, hqeq⟩
    · simp only [List.flatMap_append, List.mem_append] at hp
      rcases hp with h0 | h1
      · have := ih₀ (.inl ⟨p, h0, hpeq⟩); simp only [Val.countBorrowMut]; omega
      · have := ih₁ (.inl ⟨p, h1, hpeq⟩); simp only [Val.countBorrowMut]; omega
    · simp only [List.mem_append] at hq
      rcases hq with h0 | h1
      · have := ih₀ (.inr ⟨q, h0, τ_p, R, hqeq⟩); simp only [Val.countBorrowMut]; omega
      · have := ih₁ (.inr ⟨q, h1, τ_p, R, hqeq⟩); simp only [Val.countBorrowMut]; omega
  | sumLeft _ _ _ ih =>
    have := ih hmem; simp only [Val.countBorrowMut]; exact this
  | sumRight _ _ _ ih =>
    have := ih hmem; simp only [Val.countBorrowMut]; exact this
  | @mutNested _ ℓ' _ ρ' _ _ _ _ _ _ _ _ _ ih =>
    rcases hmem with ⟨p, hp, hpeq⟩ | ⟨q, hq, τ_p, R, hqeq⟩
    · by_cases heq : (r == ρ') = Bool.true
      · simp only [heq, ↓reduceIte, List.flatMap_cons, List.flatMap_nil, List.append_nil,
          activeBorrowMutTys, List.mem_singleton] at hp
        subst hpeq
        rcases hp with ⟨rfl, _⟩; simp [Val.countBorrowMut]
      · simp only [heq, Bool.false_eq_true, ↓reduceIte, List.flatMap_nil] at hp
        cases hp
    · split at hq
      · rcases List.mem_append.mp hq with h_cur | h_inner
        · simp only [List.mem_singleton] at h_cur; cases h_cur ▸ hqeq; simp [Val.countBorrowMut]
        · have := ih (.inr ⟨q, h_inner, τ_p, R, hqeq⟩)
          simp only [Val.countBorrowMut]; omega
      · cases hq
  | symProjInner _ _ _ _ =>
    rcases hmem with ⟨_, hp, _⟩ | ⟨_, hq, _⟩
    · cases hp
    · cases hq

omit hlc [LLBC.Iris.LLBCGS hlc GF] Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem projInputsNested_bor_dir_or_pipe_sum_pos {Ω : State} {r : RegionVar} :
    ∀ {vs : List Val} {τs : List Ty} {dir nest : List Val} {projs pipe : List AbsProj},
      ProjInputsNested Ω r vs τs dir nest projs pipe →
      ∀ {ℓ : Loan},
        ((∃ p ∈ dir.flatMap activeBorrowMutTys, p.1 = ℓ) ∨
          (∃ p ∈ pipe, ∃ τ_p R, p = .pendingProjLoans ℓ τ_p R)) →
        1 ≤ (vs.map (Val.countBorrowMut ℓ)).sum := by
  intro vs τs dir nest projs pipe hps ℓ hmem
  induction hps with
  | nil =>
    rcases hmem with ⟨_, hp, _⟩ | ⟨_, hq, _⟩
    · cases hp
    · cases hq
  | cons hh _ ih =>
    simp only [List.map_cons, List.sum_cons]
    rcases hmem with ⟨p, hp, hpeq⟩ | ⟨q, hq, τ_p, R, hqeq⟩
    · simp only [List.flatMap_append, List.mem_append] at hp
      rcases hp with h0 | h1
      · have := projInputNested_bor_dir_or_pipe_containsBorrowMut hh (.inl ⟨p, h0, hpeq⟩)
        omega
      · have := ih (.inl ⟨p, h1, hpeq⟩); omega
    · simp only [List.mem_append] at hq
      rcases hq with h0 | h1
      · have := projInputNested_bor_dir_or_pipe_containsBorrowMut hh (.inr ⟨q, h0, τ_p, R, hqeq⟩)
        omega
      · have := ih (.inr ⟨q, h1, τ_p, R, hqeq⟩); omega

omit hlc [LLBC.Iris.LLBCGS hlc GF] Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem absSumCnt_mem_eq_zero_loc {cnt : Val → Nat} :
    ∀ {abs : List RegionAbs}, absSumCnt cnt abs = 0 → ∀ A ∈ abs, ∀ w ∈ A.vals, cnt w = 0 := by
  intro abs
  induction abs with
  | nil => intro _ _ hA; cases hA
  | cons B rest ih =>
    intro hsum A hA w hw
    simp only [absSumCnt, List.map_cons, List.sum_cons] at hsum
    have hB : listSumCnt cnt B.vals = 0 := by omega
    have hrest : absSumCnt cnt rest = 0 := by dsimp only [absSumCnt]; omega
    rcases List.mem_cons.mp hA with rfl | hA'
    · clear hsum hrest ih
      have go : ∀ vs : List Val, listSumCnt cnt vs = 0 → ∀ u ∈ vs, cnt u = 0 := by
        intro vs hvs u hu; induction vs with
        | nil => cases hu
        | cons v vs ihv =>
          simp only [listSumCnt, List.map_cons, List.sum_cons] at hvs
          rcases List.mem_cons.mp hu with rfl | hu'
          · omega
          · exact ihv (by dsimp only [listSumCnt]; omega) hu'
      exact go A.vals hB w hw
    · exact ih hrest A hA' w hw

omit hlc [LLBC.Iris.LLBCGS hlc GF] Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem pendingProjWF_no_pendingProjLoans_of_isZero {Ω : State} (hpend : Ω.PendingProjWF)
    {ℓ : Loan} (hz : IsZeroOf (Val.countBorrowMut ℓ) Ω) :
    ∀ A ∈ Ω.abs, ∀ τ R, AbsProj.pendingProjLoans ℓ τ R ∉ A.projs := by
  intro A hA τ R hp
  obtain ⟨B, hB, hmem, _⟩ := hpend.loan_borrow A hA ℓ τ R hp
  have hc := absSumCnt_mem_eq_zero_loc hz.2 B hB (.borrowMut ℓ (.ignored τ)) hmem
  simp [Val.countBorrowMut] at hc

omit hlc [LLBC.Iris.LLBCGS hlc GF] Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem pendingProjWF_no_pendingProjBorrows_of_freshLoan {Ω : State} (hpend : Ω.PendingProjWF)
    {ℓ : Loan} (hfr : Ω.FreshLoan ℓ) :
    ∀ A ∈ Ω.abs, ∀ τ R, AbsProj.pendingProjBorrows ℓ τ R ∉ A.projs := by
  intro A hA τ R hp
  exact hfr (State.containsLoan_of_containsLoanMut (hpend.borrow_loan A hA ℓ τ R hp))

omit hlc [LLBC.Iris.LLBCGS hlc GF] Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem hasMutBorrows_of_collectNestedOuterRegions_ne_nil {r : RegionVar} :
    ∀ {τ : Ty}, τ.collectNestedOuterRegions r ≠ [] → τ.hasMutBorrows = Bool.true
  | .pair τ₀ τ₁, h => by
    simp only [Ty.collectNestedOuterRegions] at h
    have hne : τ₀.collectNestedOuterRegions r ++ τ₁.collectNestedOuterRegions r ≠ [] := fun he =>
      h (by simp [he])
    cases h0 : τ₀.collectNestedOuterRegions r with
    | cons _ _ =>
      have h0' : τ₀.collectNestedOuterRegions r ≠ [] := by rw [h0]; simp
      simp [Ty.hasMutBorrows, hasMutBorrows_of_collectNestedOuterRegions_ne_nil h0']
    | nil =>
      have h1 : τ₁.collectNestedOuterRegions r ≠ [] := by simpa [h0] using hne
      simp [Ty.hasMutBorrows, hasMutBorrows_of_collectNestedOuterRegions_ne_nil h1]
  | .sum τ₀ τ₁, h => by
    simp only [Ty.collectNestedOuterRegions] at h
    have hne : τ₀.collectNestedOuterRegions r ++ τ₁.collectNestedOuterRegions r ≠ [] := fun he =>
      h (by simp [he])
    cases h0 : τ₀.collectNestedOuterRegions r with
    | cons _ _ =>
      have h0' : τ₀.collectNestedOuterRegions r ≠ [] := by rw [h0]; simp
      simp [Ty.hasMutBorrows, hasMutBorrows_of_collectNestedOuterRegions_ne_nil h0']
    | nil =>
      have h1 : τ₁.collectNestedOuterRegions r ≠ [] := by simpa [h0] using hne
      simp [Ty.hasMutBorrows, hasMutBorrows_of_collectNestedOuterRegions_ne_nil h1]
  | .ref _ τ₀, h | .unsafeCell τ₀, h => by
    simp only [Ty.collectNestedOuterRegions] at h
    simp [Ty.hasMutBorrows, hasMutBorrows_of_collectNestedOuterRegions_ne_nil h]
  | .refMut _ _, _ => rfl
  | .bool, h | .int, h | .unit, h | .rawPtr _, h | .adt _, h => by
    simp [Ty.collectNestedOuterRegions] at h

omit hlc [LLBC.Iris.LLBCGS hlc GF] Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem hasMutSignature_of_nestedInner_ne_nil (fd : FunDecl)
    (hni : nestedInnerRegionsOf fd.regions (fd.params.map Prod.snd) fd.retTy ≠ []) :
    fd.hasMutSignature = Bool.true := by
  cases hne : nestedInnerRegionsOf fd.regions (fd.params.map Prod.snd) fd.retTy with
  | nil => exact absurd hne hni
  | cons r _ =>
    have hr : r ∈ nestedInnerRegionsOf fd.regions (fd.params.map Prod.snd) fd.retTy := by
      rw [hne]; exact List.mem_cons_self
    simp only [nestedInnerRegionsOf, List.mem_filter, isNestedInnerRegion, outerRegionsOfInner] at hr
    have happ : (fd.params.map (fun p => p.2)).flatMap (Ty.collectNestedOuterRegions r) ++
        fd.retTy.collectNestedOuterRegions r ≠ [] := fun he => by
      have hr2 := hr.2
      have hfm : List.flatMap (fun p : String × Ty => Ty.collectNestedOuterRegions r p.2)
          (List.map (fun τ => ("", τ)) (List.map Prod.snd fd.params)) =
          (fd.params.map Prod.snd).flatMap (Ty.collectNestedOuterRegions r) := by
        simp [List.flatMap_map]
      rw [hfm, he] at hr2; simp at hr2
    dsimp only [FunDecl.hasMutSignature]
    simp only [Bool.or_eq_true, List.any_eq_true]
    cases hps : (fd.params.map Prod.snd).flatMap (Ty.collectNestedOuterRegions r) with
    | cons _ _ =>
      have hp_ne : (fd.params.map Prod.snd).flatMap (Ty.collectNestedOuterRegions r) ≠ [] := by
        rw [hps]; simp
      have go : ∀ ps : List (Var × Ty),
          (ps.map Prod.snd).flatMap (Ty.collectNestedOuterRegions r) ≠ [] →
          ∃ p ∈ ps, p.2.collectNestedOuterRegions r ≠ [] := by
        intro ps hne_ps
        induction ps with
        | nil => simp at hne_ps
        | cons a rest ih =>
          simp only [List.map_cons, List.flatMap_cons] at hne_ps
          cases ha : a.2.collectNestedOuterRegions r with
          | cons _ _ => exact ⟨a, .head _, by rw [ha]; simp⟩
          | nil =>
            obtain ⟨p, hp, hc⟩ := ih (by simpa [ha] using hne_ps)
            exact ⟨p, .tail _ hp, hc⟩
      obtain ⟨p, hp_m, hcol⟩ := go fd.params hp_ne
      exact .inl (.inr ⟨p, hp_m, hasMutBorrows_of_collectNestedOuterRegions_ne_nil hcol⟩)
    | nil =>
      have hret : fd.retTy.collectNestedOuterRegions r ≠ [] := by simpa [hps] using happ
      exact .inr (hasMutBorrows_of_collectNestedOuterRegions_ne_nil hret)

omit hlc [LLBC.Iris.LLBCGS hlc GF] Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem collectNestedOuterRegions_mem_of_nestedMutInnerDataTysForOuter_mk
    {ρ_out r : RegionVar} :
    ∀ {τ : Ty}, Ty.nestedMutInnerDataTysForOuter ρ_out r τ ≠ [] →
      ρ_out ∈ τ.collectNestedOuterRegions r
  | .pair τ₀ τ₁, h => by
    simp only [Ty.nestedMutInnerDataTysForOuter] at h
    simp only [Ty.collectNestedOuterRegions, List.mem_eraseDups, List.mem_append]
    cases h0 : Ty.nestedMutInnerDataTysForOuter ρ_out r τ₀ with
    | cons _ _ =>
      exact .inl (collectNestedOuterRegions_mem_of_nestedMutInnerDataTysForOuter_mk (by rw [h0]; simp))
    | nil =>
      exact .inr (collectNestedOuterRegions_mem_of_nestedMutInnerDataTysForOuter_mk (by simpa [h0] using h))
  | .refMut ρ' τ_in, h => by
    dsimp only [Ty.nestedMutInnerDataTysForOuter] at h
    dsimp only [Ty.collectNestedOuterRegions]
    by_cases hcond : (ρ' == ρ_out && ρ' != r && τ_in.hasBorrows && τ_in.flatMut && τ_in.containsRegion r) = Bool.true
    · simp only [Bool.and_eq_true, beq_iff_eq] at hcond
      have h_ro : ρ' = ρ_out := hcond.1.1.1.1
      have h_rr : (ρ' != r) = Bool.true := hcond.1.1.1.2
      have h_hb : τ_in.hasBorrows = Bool.true := hcond.1.1.2
      have h_fl : τ_in.flatMut = Bool.true := hcond.1.2
      have h_cr : τ_in.containsRegion r = Bool.true := hcond.2
      have hcond' : (ρ' != r && τ_in.hasBorrows && τ_in.flatMut && τ_in.containsRegion r) = Bool.true := by
        simp [h_rr, h_hb, h_fl, h_cr]
      have heq_ite : (if (ρ' != r && τ_in.hasBorrows && τ_in.flatMut && τ_in.containsRegion r) = Bool.true
          then (ρ' :: τ_in.collectNestedOuterRegions r).eraseDups
          else τ_in.collectNestedOuterRegions r) =
          (ρ_out :: τ_in.collectNestedOuterRegions r).eraseDups := by
        rw [hcond']; simp [h_ro]
      rw [heq_ite, List.mem_eraseDups]
      exact List.mem_cons_self
    · exact False.elim (h (by simp [hcond]))
  | .bool, h | .int, h | .unit, h | .rawPtr _, h | .sum _ _, h | .ref _ _, h
  | .unsafeCell _, h | .adt _, h => by
    simp [Ty.nestedMutInnerDataTysForOuter] at h

omit hlc [LLBC.Iris.LLBCGS hlc GF] Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem find?_zip_fst_eq_mk {rs : List RegionVar} {ids : List AbsId}
    (hnd_id : ids.Nodup) (hlen : ids.length = rs.length) :
    ∀ i (hi : i < ids.length),
      (ids.zip rs).find? (fun p => p.1 == ids[i]) = some (ids[i], rs[i]'(by omega)) := by
  induction ids generalizing rs with
  | nil => intro i hi; cases hi
  | cons id ids ih =>
    cases rs with
    | nil => simp at hlen
    | cons r rs =>
      simp only [List.nodup_cons] at hnd_id
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      intro i hi
      cases i with
      | zero => simp [List.zip_cons_cons]
      | succ j =>
        have hj : j < ids.length := Nat.lt_of_succ_lt_succ hi
        have hne : id ≠ ids[j] := fun h => hnd_id.1 (h ▸ List.getElem_mem hj)
        change ((id, r) :: ids.zip rs).find? (fun p => p.1 == ids[j]) = some (ids[j], rs[j])
        simp only [List.find?_cons, beq_false_of_ne hne]
        exact ih hnd_id.2 hlen j hj

omit hlc [LLBC.Iris.LLBCGS hlc GF] Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem find?_zip_fst_none_mk {α β : Type _} [BEq α] [LawfulBEq α] :
    ∀ {xs : List α} {ys : List β} {a : α}, a ∉ xs → (xs.zip ys).find? (fun p => p.1 == a) = none
  | [], _, _, _ => rfl
  | _ :: _, [], _, _ => rfl
  | x :: xs, _ :: ys, a, ha => by
    have hne : x ≠ a := fun h => ha (h ▸ List.mem_cons_self)
    simp only [List.zip_cons_cons, List.find?_cons, beq_false_of_ne hne]
    exact find?_zip_fst_none_mk fun h => ha (List.mem_cons_of_mem _ h)

omit hlc [LLBC.Iris.LLBCGS hlc GF] Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem find?_muts_mem_mk {muts : List RetMutLeafN}
    (hnd : (muts.map RetMutLeafN.ℓ_out).Nodup) {m : RetMutLeafN} (hm : m ∈ muts) :
    muts.find? (fun m' => m'.ℓ_out == m.ℓ_out) = some m := by
  induction muts with
  | nil => cases hm
  | cons a rest ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnd
    rcases List.mem_cons.mp hm with rfl | hm'
    · simp
    · have hne : a.ℓ_out ≠ m.ℓ_out := fun h => hnd.1 ⟨m, hm', h.symm⟩
      simp only [List.find?_cons, beq_false_of_ne hne]; exact ih hnd.2 hm'

omit hlc [LLBC.Iris.LLBCGS hlc GF] Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem find?_muts_none_mk {muts : List RetMutLeafN} {ℓ : Loan}
    (hnot : ℓ ∉ muts.map RetMutLeafN.ℓ_out) :
    muts.find? (fun m => m.ℓ_out == ℓ) = none := by
  induction muts with
  | nil => rfl
  | cons a rest ih =>
    have hne : a.ℓ_out ≠ ℓ := fun h => hnot (h ▸ List.mem_cons_self)
    simp only [List.find?_cons, beq_false_of_ne hne]
    exact ih fun hm => hnot (List.mem_cons_of_mem _ hm)

omit hlc [LLBC.Iris.LLBCGS hlc GF] Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem find?_pairs_mem_mk {α β : Type _} [BEq α] [LawfulBEq α] :
    ∀ {xs : List (α × β)}, (xs.map Prod.fst).Nodup → ∀ {a : α} {b : β}, (a, b) ∈ xs →
      xs.find? (fun p => p.1 == a) = some (a, b)
  | [], _, _, _, h => by cases h
  | (x, y) :: rest, hnd, a, b, hmem => by
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnd
    rcases List.mem_cons.mp hmem with heq | hmem'
    · cases heq; simp
    · have hne : x ≠ a := fun h => hnd.1 ⟨(a, b), hmem', h.symm⟩
      simp only [List.find?_cons, beq_false_of_ne hne]
      exact find?_pairs_mem_mk hnd.2 hmem'

omit hlc [LLBC.Iris.LLBCGS hlc GF] Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem find?_pairs_none_mk {α β : Type _} [BEq α] [LawfulBEq α] :
    ∀ {xs : List (α × β)} {a : α}, a ∉ xs.map Prod.fst → xs.find? (fun p => p.1 == a) = none
  | [], _, _ => rfl
  | (x, _) :: rest, a, hnot => by
    have hne : x ≠ a := fun h => hnot (h ▸ List.mem_cons_self)
    simp only [List.find?_cons, beq_false_of_ne hne]
    exact find?_pairs_none_mk fun h => hnot (List.mem_cons_of_mem _ h)

omit hlc [LLBC.Iris.LLBCGS hlc GF] Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem flatMap_length_ge_two_mk {α β : Type _} {f : α → List β} :
    ∀ {xs : List α}, xs.Nodup → ∀ {a b : α}, a ∈ xs → b ∈ xs → a ≠ b →
      (f a).length + (f b).length ≤ (xs.flatMap f).length
  | [], _, _, _, ha, _, _ => by cases ha
  | x :: xs, hnd, a, b, ha, hb, hne => by
    have hle_mem : ∀ {y : α} {ys : List α}, y ∈ ys → (f y).length ≤ (ys.flatMap f).length := by
      intro y ys hy; induction ys with
      | nil => cases hy
      | cons z zs ihz =>
        simp only [List.flatMap_cons, List.length_append]
        rcases List.mem_cons.mp hy with rfl | hy'
        · exact Nat.le_add_right _ _
        · exact Nat.le_trans (ihz hy') (Nat.le_add_left _ _)
    simp only [List.nodup_cons] at hnd
    simp only [List.flatMap_cons, List.length_append]
    rcases List.mem_cons.mp ha with rfl | ha'
    · rcases List.mem_cons.mp hb with rfl | hb'
      · exact False.elim (hne rfl)
      · have := hle_mem hb'; omega
    · rcases List.mem_cons.mp hb with rfl | hb'
      · have := hle_mem ha'; omega
      · exact Nat.le_trans (flatMap_length_ge_two_mk hnd.2 ha' hb' hne) (Nat.le_add_left _ _)

omit hlc [LLBC.Iris.LLBCGS hlc GF] Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem activeMuts_unique_region_mk (fd : FunDecl)
    (hws2 : wellShapedNested2Sig fd.regions (fd.params.map Prod.snd) fd.retTy = Bool.true)
    (hret_regs : ∀ ρ ∈ fd.retTy.nonStaticRegions, ρ ∈ fd.regions)
    {muts : List RetMutLeafN}
    (_hmut_reg : ∀ m ∈ muts, m.ρ ∈ fd.retTy.allRegions)
    (hmut_noself : ∀ m ∈ muts, isNestedMutSlot m.τ = Bool.true → m.τ.containsRegion m.ρ = Bool.false)
    (hmut_gb : ∀ r ∈ nestedInnerRegionsOf fd.regions (fd.params.map Prod.snd) fd.retTy,
      ∀ m ∈ muts, isNestedMutSlot m.τ = Bool.true → m.τ.containsRegion r = Bool.true →
        giveBackDataTy? [r] m.τ = some (eraseTyData m.τ))
    (houter_child : ∀ ρ_out r,
      Ty.nestedMutInnerDataTysForOuter ρ_out r fd.retTy =
        (muts.filter (fun m => m.ρ == ρ_out && m.ρ != r && isNestedMutSlot m.τ && m.τ.containsRegion r)).filterMap
          (fun m => giveBackDataTy? [r] m.τ)) :
    ∀ {m : RetMutLeafN} {r₁ r₂ : RegionVar},
      m ∈ muts →
      r₁ ∈ nestedInnerRegionsOf fd.regions (fd.params.map Prod.snd) fd.retTy →
      r₂ ∈ nestedInnerRegionsOf fd.regions (fd.params.map Prod.snd) fd.retTy →
      isNestedMutSlot m.τ = Bool.true →
      m.τ.containsRegion r₁ = Bool.true →
      m.τ.containsRegion r₂ = Bool.true →
      r₁ = r₂ := by
  intro m r₁ r₂ hm hr₁ hr₂ hnm hcr₁ hcr₂
  by_cases heq : r₁ = r₂
  · exact heq
  · exfalso
    let paramTys := fd.params.map Prod.snd
    let nestedInner := nestedInnerRegionsOf fd.regions paramTys fd.retTy
    let outerOf := outerRegionsOfInnerTys paramTys fd.retTy
    have hne_ni : nestedInnerRegionsOf fd.regions (fd.params.map Prod.snd) fd.retTy ≠ [] := fun h => by
      have h' : r₁ ∈ nestedInnerRegionsOf fd.regions (fd.params.map Prod.snd) fd.retTy := hr₁
      rw [h] at h'; cases h'
    have hnd_reg : fd.regions.Nodup := wellShapedNested2Sig_nodup hne_ni hws2
    have hnd_ni : nestedInner.Nodup := list_nodup_filter _ hnd_reg
    have hne1 : m.ρ ≠ r₁ := fun h => by subst h; rw [hmut_noself m hm hnm] at hcr₁; cases hcr₁
    have hne2 : m.ρ ≠ r₂ := fun h => by subst h; rw [hmut_noself m hm hnm] at hcr₂; cases hcr₂
    have hpos_fun : ∀ r, m.ρ ≠ r → m.τ.containsRegion r = Bool.true →
        giveBackDataTy? [r] m.τ = some (eraseTyData m.τ) →
        0 < (Ty.nestedMutInnerDataTysForOuter m.ρ r fd.retTy).length := by
      intro r hner hcr hgb
      rw [houter_child m.ρ r]
      have hfil : m ∈ muts.filter (fun m' => m'.ρ == m.ρ && m'.ρ != r && isNestedMutSlot m'.τ && m'.τ.containsRegion r) := by
        refine List.mem_filter.mpr ⟨hm, ?_⟩
        simp [bne_iff_ne.mpr hner, hnm, hcr]
      obtain ⟨xs₀, xs₁, hsp⟩ := List.mem_iff_append.mp hfil
      rw [hsp, List.filterMap_append, List.filterMap_cons, hgb, List.length_append, List.length_cons]
      omega
    have hmem_outer : ∀ r, 0 < (Ty.nestedMutInnerDataTysForOuter m.ρ r fd.retTy).length →
        m.ρ ∈ outerOf r := by
      intro r hpos
      dsimp only [outerOf, outerRegionsOfInnerTys, outerRegionsOfInner]
      rw [List.mem_eraseDups]
      refine List.mem_append_right _ (collectNestedOuterRegions_mem_of_nestedMutInnerDataTysForOuter_mk ?_)
      cases hne_l : Ty.nestedMutInnerDataTysForOuter m.ρ r fd.retTy with
      | nil => simp [hne_l] at hpos
      | cons _ _ => simp
    have hpos1 := hpos_fun r₁ hne1 hcr₁ (hmut_gb r₁ hr₁ m hm hnm hcr₁)
    have hpos2 := hpos_fun r₂ hne2 hcr₂ (hmut_gb r₂ hr₂ m hm hnm hcr₂)
    have ho1 := hmem_outer r₁ hpos1
    have ho2 := hmem_outer r₂ hpos2
    have hm_reg : m.ρ ∈ fd.regions :=
      List.contains_iff_mem.mp (wellShapedNested2Sig_outer_closed hne_ni hws2 hr₁ m.ρ ho1).1
    have huniq := outActiveParent_unique_dataTys fd hws2 hret_regs hr₁ ho1 hm_reg
    have hsum := @flatMap_length_ge_two_mk RegionVar DataTy
      (fun ρ_in => Ty.nestedMutInnerDataTysForOuter m.ρ ρ_in fd.retTy)
      (nestedInner.filter (fun ρ_in => (outerOf ρ_in).contains m.ρ))
      (list_nodup_filter _ hnd_ni) r₁ r₂
      (List.mem_filter.mpr ⟨hr₁, List.elem_iff.mpr ho1⟩)
      (List.mem_filter.mpr ⟨hr₂, List.elem_iff.mpr ho2⟩) heq
    have hlen_child : fd.outerChildDataTysAt m.ρ =
        (nestedInner.filter (fun ρ_in => (outerOf ρ_in).contains m.ρ)).flatMap
          (fun ρ_in => Ty.nestedMutInnerDataTysForOuter m.ρ ρ_in fd.retTy) := rfl
    rw [← hlen_child, huniq] at hsum
    omega

omit hlc [LLBC.Iris.LLBCGS hlc GF] Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem childSlotPairs_nodup_fst_mk
    {fd : FunDecl}
    (hws2 : wellShapedNested2Sig fd.regions (fd.params.map Prod.snd) fd.retTy = Bool.true)
    (hret_regs : ∀ ρ ∈ fd.retTy.nonStaticRegions, ρ ∈ fd.regions)
    {muts : List RetMutLeafN}
    (hmut_nd : (muts.map RetMutLeafN.ℓ_out).Nodup)
    (hmut_reg : ∀ m ∈ muts, m.ρ ∈ fd.retTy.allRegions)
    (hmut_noself : ∀ m ∈ muts, isNestedMutSlot m.τ = Bool.true → m.τ.containsRegion m.ρ = Bool.false)
    (hmut_gb : ∀ r ∈ nestedInnerRegionsOf fd.regions (fd.params.map Prod.snd) fd.retTy,
      ∀ m ∈ muts, isNestedMutSlot m.τ = Bool.true → m.τ.containsRegion r = Bool.true →
        giveBackDataTy? [r] m.τ = some (eraseTyData m.τ))
    (houter_child : ∀ ρ_out r,
      Ty.nestedMutInnerDataTysForOuter ρ_out r fd.retTy =
        (muts.filter (fun m => m.ρ == ρ_out && m.ρ != r && isNestedMutSlot m.τ && m.τ.containsRegion r)).filterMap
          (fun m => giveBackDataTy? [r] m.τ))
    (id_main id_pipe : RegionVar → AbsId)
    (hnd_ni : (nestedInnerRegionsOf fd.regions (fd.params.map Prod.snd) fd.retTy).Nodup) :
    let nestedInner := nestedInnerRegionsOf fd.regions (fd.params.map Prod.snd) fd.retTy
    let pairs := nestedInner.flatMap fun r =>
      (muts.filter (fun m => isNestedMutSlot m.τ && m.τ.containsRegion r)).mapIdx fun idx m =>
        (m.ℓ_out, SlotKey.childOut (id_main m.ρ) (id_pipe r) idx)
    (pairs.map Prod.fst).Nodup := by
  intro nestedInner pairs
  have hnodup_filter_fst : ∀ r, ((muts.filter (fun m => isNestedMutSlot m.τ && m.τ.containsRegion r)).map
      RetMutLeafN.ℓ_out).Nodup := fun r => by
    suffices hgen : ∀ (ms : List RetMutLeafN) (p : RetMutLeafN → Bool),
        (ms.map RetMutLeafN.ℓ_out).Nodup → ((ms.filter p).map RetMutLeafN.ℓ_out).Nodup from
      hgen muts _ hmut_nd
    intro ms p hnd
    induction ms with
    | nil => exact .nil
    | cons a rest ih =>
      simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnd
      by_cases hp : p a = Bool.true
      · simp only [List.filter_cons, hp, ↓reduceIte, List.map_cons, List.nodup_cons, List.mem_map]
        exact ⟨fun ⟨m, hm, heq⟩ => hnd.1 ⟨m, (List.mem_filter.mp hm).1, heq⟩, ih hnd.2⟩
      · have hpf : p a = Bool.false := Bool.eq_false_iff.mpr hp
        simp only [List.filter_cons, hpf, Bool.false_eq_true, ↓reduceIte]
        exact ih hnd.2
  have hsub_fst : ∀ r,
      ((muts.filter (fun m => isNestedMutSlot m.τ && m.τ.containsRegion r)).mapIdx fun idx m =>
        (m.ℓ_out, SlotKey.childOut (id_main m.ρ) (id_pipe r) idx)).map Prod.fst =
      (muts.filter (fun m => isNestedMutSlot m.τ && m.τ.containsRegion r)).map RetMutLeafN.ℓ_out := by
    intro r; apply List.ext_getElem <;> simp [List.length_mapIdx, List.getElem_map, List.getElem_mapIdx]
  have hdisj : ∀ r₁ ∈ nestedInner, ∀ r₂ ∈ nestedInner, r₁ ≠ r₂ →
      ∀ x ∈ (muts.filter (fun m => isNestedMutSlot m.τ && m.τ.containsRegion r₁)).map RetMutLeafN.ℓ_out,
        x ∉ (muts.filter (fun m => isNestedMutSlot m.τ && m.τ.containsRegion r₂)).map RetMutLeafN.ℓ_out := by
    intro r₁ hr₁ r₂ hr₂ hne x hx₁ hx₂
    obtain ⟨m₁, hm₁, rfl⟩ := List.mem_map.mp hx₁
    obtain ⟨m₂, hm₂, heq_ℓ⟩ := List.mem_map.mp hx₂
    obtain ⟨hm₁_in, hc₁⟩ := List.mem_filter.mp hm₁
    obtain ⟨hm₂_in, hc₂⟩ := List.mem_filter.mp hm₂
    simp only [Bool.and_eq_true] at hc₁ hc₂
    have hm_eq : m₁ = m₂ := by
      have hf1 := find?_muts_mem_mk hmut_nd hm₁_in
      have hf2 := find?_muts_mem_mk hmut_nd hm₂_in
      rw [heq_ℓ, hf1] at hf2; cases hf2; rfl
    subst hm_eq
    exact hne (activeMuts_unique_region_mk fd hws2 hret_regs hmut_reg hmut_noself hmut_gb houter_child
      hm₁_in hr₁ hr₂ hc₁.1 hc₁.2 hc₂.2)
  have hmap_nd : (nestedInner.flatMap (fun r =>
      ((muts.filter (fun m => isNestedMutSlot m.τ && m.τ.containsRegion r)).mapIdx fun idx m =>
        (m.ℓ_out, SlotKey.childOut (id_main m.ρ) (id_pipe r) idx)).map Prod.fst)).Nodup := by
    suffices hgen : ∀ (ni : List RegionVar), ni.Nodup →
        (∀ r₁ ∈ ni, ∀ r₂ ∈ ni, r₁ ≠ r₂ →
          ∀ x ∈ (muts.filter (fun m => isNestedMutSlot m.τ && m.τ.containsRegion r₁)).map RetMutLeafN.ℓ_out,
            x ∉ (muts.filter (fun m => isNestedMutSlot m.τ && m.τ.containsRegion r₂)).map RetMutLeafN.ℓ_out) →
        (ni.flatMap (fun r =>
          ((muts.filter (fun m => isNestedMutSlot m.τ && m.τ.containsRegion r)).mapIdx fun idx m =>
            (m.ℓ_out, SlotKey.childOut (id_main m.ρ) (id_pipe r) idx)).map Prod.fst)).Nodup from
      hgen nestedInner hnd_ni hdisj
    intro ni hnd_i hdisj_i
    induction ni with
    | nil => exact .nil
    | cons r rs ih =>
      simp only [List.nodup_cons, List.flatMap_cons] at hnd_i ⊢
      refine List.nodup_append.mpr ⟨by rw [hsub_fst r]; exact hnodup_filter_fst r,
        ih hnd_i.2 (fun r₁ h1 r₂ h2 => hdisj_i r₁ (.tail _ h1) r₂ (.tail _ h2)), ?_⟩
      intro a ha b hb heq; subst heq
      rw [hsub_fst r] at ha
      obtain ⟨r₂, hr₂, hb₂⟩ := List.mem_flatMap.mp hb
      rw [hsub_fst r₂] at hb₂
      exact hdisj_i r List.mem_cons_self r₂ (.tail _ hr₂) (fun h => hnd_i.1 (h ▸ hr₂)) a ha hb₂
  simpa only [pairs, List.map_flatMap] using hmap_nd

omit hlc [LLBC.Iris.LLBCGS hlc GF] Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem perm_buildNestedAbsList_main_vals_symBs
    {regions nestedInner : List RegionVar} {absIds pipeIds : List AbsId}
    {outerOf : RegionVar → List RegionVar}
    {A_in A_out : RegionVar → List Val × List AbsProj} {P_in P_out : RegionVar → List AbsProj}
    {pipeChildTys : RegionVar → List DataTy}
    {outerEdgeTys : RegionVar → RegionVar → List DataTy}
    {noPureShr : Bool}
    (hin_clean : ∀ r ∈ regions, ((A_in r).1.flatMap valAllSymBs) = []) :
    let As := buildNestedAbsList regions nestedInner absIds pipeIds outerOf (fun _ => [])
      (fun r => P_in r ++ P_out r) (fun r => (A_in r).1 ++ (A_out r).1)
      (fun r => (A_in r).2 ++ (A_out r).2) pipeChildTys outerEdgeTys noPureShr
    (As.flatMap fun A => A.vals.flatMap valAllSymBs).Perm
      (regions.flatMap fun r => (A_out r).1.flatMap valAllSymBs) := by
  intro As
  dsimp only [As, buildNestedAbsList]
  have go : ∀ rs : List RegionVar, (∀ r ∈ rs, ((A_in r).1.flatMap valAllSymBs) = []) →
      ((rs.flatMap fun ρ =>
        let id_main := (lookupRegionAbsId? (absIds.zip regions) ρ).getD 0
        if nestedInner.contains ρ then
          let id_pipe := (lookupRegionAbsId? (pipeIds.zip nestedInner) ρ).getD 0
          let pipeWaits := (outerOf ρ).filterMap (lookupRegionAbsId? (absIds.zip regions))
          [ RegionAbs.mk id_pipe [ρ] [] (P_in ρ ++ P_out ρ) pipeWaits [(id_main, pipeChildTys ρ)] noPureShr,
            RegionAbs.mk id_main [ρ] ((A_in ρ).1 ++ (A_out ρ).1) ((A_in ρ).2 ++ (A_out ρ).2) [id_pipe] [] noPureShr ]
        else
          let outEdges := (nestedInner.filter (fun r_in => (outerOf r_in).contains ρ)).filterMap fun r_in =>
            (lookupRegionAbsId? (pipeIds.zip nestedInner) r_in).map fun id_p => (id_p, outerEdgeTys ρ r_in)
          [ RegionAbs.mk id_main [ρ] ((A_in ρ).1 ++ (A_out ρ).1) ((A_in ρ).2 ++ (A_out ρ).2) [] outEdges noPureShr ]).flatMap
        fun (A : RegionAbs) => A.vals.flatMap valAllSymBs).Perm
        (rs.flatMap fun r => (A_out r).1.flatMap valAllSymBs) := by
    intro rs hrs
    induction rs with
    | nil => simp
    | cons r rs ih =>
      have hin0 : ((A_in r).1.flatMap valAllSymBs) = [] := hrs r List.mem_cons_self
      have htail := ih fun x hx => hrs x (List.mem_cons_of_mem _ hx)
      simp only [List.flatMap_cons]
      split
      · simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.nil_append,
          List.flatMap_append, hin0]
        exact .append .rfl htail
      · simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil,
          List.flatMap_append, hin0, List.nil_append]
        exact .append .rfl htail
  exact go regions hin_clean

omit hlc [LLBC.Iris.LLBCGS hlc GF] Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem foldAbsFrac_buildNestedAbsList
    {regions nestedInner : List RegionVar} {absIds pipeIds : List AbsId}
    {outerOf : RegionVar → List RegionVar}
    {pipeProjs mainProjs : RegionVar → List AbsProj}
    {mainVals : RegionVar → List Val}
    {pipeChildTys : RegionVar → List DataTy}
    {outerEdgeTys : RegionVar → RegionVar → List DataTy}
    {noPureShr : Bool}
    (fracsOut' : AbsId → FracMap) (fR : RegionVar → FracMap)
    (hmain : ∀ r ∈ regions, fracsOut' ((lookupRegionAbsId? (absIds.zip regions) r).getD 0) = fR r)
    (hpipe : ∀ r ∈ nestedInner, fracsOut' ((lookupRegionAbsId? (pipeIds.zip nestedInner) r).getD 0) = FracMap.empty) :
    foldAbsFrac (buildNestedAbsList regions nestedInner absIds pipeIds outerOf (fun _ => [])
        pipeProjs mainVals mainProjs pipeChildTys outerEdgeTys noPureShr) fracsOut' =
      regions.foldr (fun r acc => FracMap.add (fR r) acc) FracMap.empty := by
  dsimp only [buildNestedAbsList]
  have hgo : ∀ rs : List RegionVar, (∀ r ∈ rs, r ∈ regions) →
      foldAbsFrac (rs.flatMap fun ρ =>
        let id_main := (lookupRegionAbsId? (absIds.zip regions) ρ).getD 0
        if nestedInner.contains ρ then
          let id_pipe := (lookupRegionAbsId? (pipeIds.zip nestedInner) ρ).getD 0
          let pipeWaits := (outerOf ρ).filterMap (lookupRegionAbsId? (absIds.zip regions))
          [ { absId := id_pipe, regions := [ρ], vals := [], projs := pipeProjs ρ, waitsOn := pipeWaits,
              edgeOutTys := [(id_main, pipeChildTys ρ)], noPureShr := noPureShr },
            { absId := id_main, regions := [ρ], vals := mainVals ρ, projs := mainProjs ρ, waitsOn := [id_pipe],
              edgeOutTys := [], noPureShr := noPureShr } ]
        else
          let outEdges := (nestedInner.filter (fun r_in => (outerOf r_in).contains ρ)).filterMap fun r_in =>
            (lookupRegionAbsId? (pipeIds.zip nestedInner) r_in).map fun id_p => (id_p, outerEdgeTys ρ r_in)
          [ { absId := id_main, regions := [ρ], vals := mainVals ρ, projs := mainProjs ρ, waitsOn := [],
              edgeOutTys := outEdges, noPureShr := noPureShr } ])
        fracsOut' = rs.foldr (fun r acc => FracMap.add (fR r) acc) FracMap.empty := by
    intro rs hrs
    induction rs with
    | nil => rfl
    | cons r rs ih =>
      have hr := hrs r List.mem_cons_self
      simp only [List.flatMap_cons, List.foldr_cons]
      have htail := ih fun x hx => hrs x (List.mem_cons_of_mem _ hx)
      by_cases hn : nestedInner.contains r = Bool.true
      · have hr_ni : r ∈ nestedInner := List.contains_iff_mem.mp hn
        simp only [hn, ↓reduceIte, List.cons_append, List.nil_append, foldAbsFrac, List.foldr_cons]
        rw [hpipe r hr_ni, FracMap.empty_add, hmain r hr]
        exact congrArg (FracMap.add (fR r)) htail
      · have hnf : nestedInner.contains r = Bool.false := Bool.eq_false_iff.mpr hn
        simp only [hnf, Bool.false_eq_true, ↓reduceIte, List.singleton_append, foldAbsFrac, List.foldr_cons]
        rw [hmain r hr]
        exact congrArg (FracMap.add (fR r)) htail
  exact hgo regions fun _ h => h

omit hlc [LLBC.Iris.LLBCGS hlc GF] Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem newEdges_wf_and_fresh
    {Ω_n : State} {regions nestedInner : List RegionVar} {absIds pipeIds : List AbsId}
    {outerOf : RegionVar → List RegionVar}
    {pipeVals mainVals : RegionVar → List Val}
    {pipeProjs mainProjs : RegionVar → List AbsProj}
    {pipeChildTys : RegionVar → List DataTy}
    {outerEdgeTys : RegionVar → RegionVar → List DataTy}
    {noPureShr : Bool}
    (outerChildEdge : RegionVar → RegionVar → List DataVal → IProp GF)
    (hndR : regions.Nodup) (hsub : ∀ r ∈ nestedInner, r ∈ regions) (hndNI : nestedInner.Nodup)
    (hlenA : absIds.length = regions.length) (hlenP : pipeIds.length = nestedInner.length)
    (hfresh_ids : ∀ id ∈ absIds ++ pipeIds, Ω_n.FreshAbsId id) :
    let id_main := fun r => (lookupRegionAbsId? (absIds.zip regions) r).getD 0
    let id_pipe := fun r => (lookupRegionAbsId? (pipeIds.zip nestedInner) r).getD 0
    let As := buildNestedAbsList regions nestedInner absIds pipeIds outerOf pipeVals pipeProjs mainVals mainProjs
      pipeChildTys outerEdgeTys noPureShr
    let newEdges : List (HandoffEdge GF) :=
      (regions.filter (fun ρ' => !nestedInner.contains ρ')).flatMap fun ρ' =>
        (nestedInner.filter (fun ρ_in => (outerOf ρ_in).contains ρ')).map fun ρ_in =>
          ⟨id_main ρ', id_pipe ρ_in, outerChildEdge ρ' ρ_in, iprop(emp)⟩
    HandoffEdgesWF (Ω_n.pushAbsList As) newEdges ∧
    (∀ e ∈ newEdges, e.prodId ∉ Ω_n.abs.map RegionAbs.absId ∧ e.consId ∉ Ω_n.abs.map RegionAbs.absId) := by
  intro id_main id_pipe As newEdges
  have mem_As_main : ∀ r ∈ regions, ∃ A ∈ As, A.absId = id_main r := by
    intro r hr
    by_cases hn : nestedInner.contains r = Bool.true
    · have hr_ni : r ∈ nestedInner := List.contains_iff_mem.mp hn
      refine ⟨RegionAbs.mk (id_main r) [r] (mainVals r) (mainProjs r) [id_pipe r] [] noPureShr, ?_, rfl⟩
      exact List.mem_flatMap.mpr ⟨r, hr, by simp [hr_ni, id_main, id_pipe]⟩
    · have hr_nni : r ∉ nestedInner := fun h => hn (List.contains_iff_mem.mpr h)
      let outEdges := (nestedInner.filter (fun r_in => (outerOf r_in).contains r)).filterMap fun r_in =>
        (lookupRegionAbsId? (pipeIds.zip nestedInner) r_in).map fun id_p => (id_p, outerEdgeTys r r_in)
      refine ⟨RegionAbs.mk (id_main r) [r] (mainVals r) (mainProjs r) [] outEdges noPureShr, ?_, rfl⟩
      exact List.mem_flatMap.mpr ⟨r, hr, by simp [hr_nni, id_main, outEdges]⟩
  have mem_As_pipe : ∀ r ∈ nestedInner, ∃ A ∈ As, A.absId = id_pipe r ∧
      A.waitsOn = (outerOf r).filterMap (lookupRegionAbsId? (absIds.zip regions)) := by
    intro r hr
    refine ⟨RegionAbs.mk (id_pipe r) [r] (pipeVals r) (pipeProjs r)
      ((outerOf r).filterMap (lookupRegionAbsId? (absIds.zip regions)))
      [(id_main r, pipeChildTys r)] noPureShr, ?_, rfl, rfl⟩
    exact List.mem_flatMap.mpr ⟨r, hsub r hr, by simp [hr, id_pipe, id_main]⟩
  have id_main_mem : ∀ r ∈ regions, id_main r ∈ absIds := fun r hr => by
    obtain ⟨id_m, hid_m, hget_id, _⟩ := lookupRegionAbsId?_mem_getD hndR hlenA hr
    dsimp only [id_main]; rw [hget_id]; exact hid_m
  have id_pipe_mem : ∀ r ∈ nestedInner, id_pipe r ∈ pipeIds := fun r hr => by
    obtain ⟨id_p, hid_p, hget_id, _⟩ := lookupRegionAbsId?_mem_getD hndNI hlenP hr
    dsimp only [id_pipe]; rw [hget_id]; exact hid_p
  refine ⟨fun e he => ?_, fun e he => ?_⟩
  · obtain ⟨ρ', hρ', he'⟩ := List.mem_flatMap.mp he
    obtain ⟨ρ_in, hρ_in, rfl⟩ := List.mem_map.mp he'
    have hρ'_r := (List.mem_filter.mp hρ').1
    have ⟨hρ_in_m, hρ'_in_o⟩ := List.mem_filter.mp hρ_in
    obtain ⟨P, hP, hPid⟩ := mem_As_main ρ' hρ'_r
    obtain ⟨C, hC, hCid, hCw⟩ := mem_As_pipe ρ_in hρ_in_m
    refine ⟨⟨P, List.mem_append_right _ hP, hPid⟩,
      ⟨C, List.mem_append_right _ hC, hCid, ?_⟩⟩
    rw [hCw]
    obtain ⟨id_m, _, hget_id, hlk⟩ := lookupRegionAbsId?_mem_getD hndR hlenA hρ'_r
    refine List.mem_filterMap.mpr ⟨ρ', List.contains_iff_mem.mp hρ'_in_o, ?_⟩
    dsimp only [id_main]; rw [hget_id]; exact hlk
  · obtain ⟨ρ', hρ', he'⟩ := List.mem_flatMap.mp he
    obtain ⟨ρ_in, hρ_in, rfl⟩ := List.mem_map.mp he'
    have hρ'_r := (List.mem_filter.mp hρ').1
    have hρ_in_m := (List.mem_filter.mp hρ_in).1
    constructor
    · intro hm; obtain ⟨B, hB, hBid⟩ := List.mem_map.mp hm
      exact hfresh_ids _ (List.mem_append_left _ (id_main_mem ρ' hρ'_r)) ⟨B, hB, hBid⟩
    · intro hm; obtain ⟨B, hB, hBid⟩ := List.mem_map.mp hm
      exact hfresh_ids _ (List.mem_append_right _ (id_pipe_mem ρ_in hρ_in_m)) ⟨B, hB, hBid⟩

end MkNestedHelpers

/-! ## Section 2: `call_nested_post_assign` for `InstSig.mkNested` -/

section MkNestedCallPost

variable {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
  {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]

private theorem nodup_perm_of_mem_iff_mk {α : Type _} :
    ∀ {xs ys : List α}, xs.Nodup → ys.Nodup → (∀ x, x ∈ xs ↔ x ∈ ys) → xs.Perm ys
  | [], ys, _, _, hm => by
    cases ys with
    | nil => exact .nil
    | cons y _ => exact False.elim (by cases (hm y).mpr List.mem_cons_self)
  | x :: xs, ys, hndx, hndy, hm => by
    have hxy : x ∈ ys := (hm x).mp List.mem_cons_self
    obtain ⟨ys₁, ys₂, rfl⟩ := List.mem_iff_append.mp hxy
    have hperm_mid : (x :: (ys₁ ++ ys₂)).Perm (ys₁ ++ x :: ys₂) := List.perm_middle.symm
    have hnd_sub : (ys₁ ++ ys₂).Nodup := (List.nodup_cons.mp (hperm_mid.nodup_iff.mpr hndy)).2
    have hm_sub : ∀ z, z ∈ xs ↔ z ∈ ys₁ ++ ys₂ := by
      intro z; constructor
      · intro hz
        have hzx : z ≠ x := fun h => (List.nodup_cons.mp hndx).1 (h ▸ hz)
        have hzy : z ∈ ys₁ ++ x :: ys₂ := (hm z).mp (.tail _ hz)
        rcases List.mem_append.mp hzy with h1 | h2
        · exact List.mem_append_left _ h1
        · rcases List.mem_cons.mp h2 with rfl | h2'
          · exact absurd rfl hzx
          · exact List.mem_append_right _ h2'
      · intro hz
        have hzx : z ≠ x := fun h => (List.nodup_cons.mp (hperm_mid.nodup_iff.mpr hndy)).1 (h ▸ hz)
        have hzy : z ∈ ys₁ ++ x :: ys₂ := by
          rcases List.mem_append.mp hz with h1 | h2
          · exact List.mem_append_left _ h1
          · exact List.mem_append_right _ (.tail _ h2)
        exact ((List.mem_cons.mp ((hm z).mpr hzy))).resolve_left hzx
    exact (List.Perm.cons x (nodup_perm_of_mem_iff_mk (List.nodup_cons.mp hndx).2 hnd_sub hm_sub)).trans hperm_mid

private theorem list_filter_contains_length_eq_mk {regions nestedInner : List RegionVar}
    (hndR : regions.Nodup) (hsub : ∀ r ∈ nestedInner, r ∈ regions) (hndNI : nestedInner.Nodup) :
    (regions.filter (fun r => nestedInner.contains r)).length = nestedInner.length := by
  have hndF : (regions.filter (fun r => nestedInner.contains r)).Nodup :=
    list_nodup_filter _ hndR
  refine (nodup_perm_of_mem_iff_mk hndF hndNI fun r => ?_).length_eq
  simp only [List.mem_filter, List.contains_iff_mem]
  exact ⟨And.right, fun hr => ⟨hsub r hr, hr⟩⟩

private theorem buildNestedAbsList_length_mk (regions nestedInner : List RegionVar)
    (absIds pipeIds : List AbsId) (outerOf : RegionVar → List RegionVar)
    (pipeVals : RegionVar → List Val) (pipeProjs : RegionVar → List AbsProj)
    (mainVals : RegionVar → List Val) (mainProjs : RegionVar → List AbsProj)
    (pipeChildTys : RegionVar → List DataTy := fun _ => [])
    (outerEdgeTys : RegionVar → RegionVar → List DataTy := fun _ _ => [])
    (noPureShr : Bool := Bool.false) :
    (buildNestedAbsList regions nestedInner absIds pipeIds outerOf pipeVals pipeProjs mainVals mainProjs
        pipeChildTys outerEdgeTys noPureShr).length =
      regions.length + (regions.filter (fun r => nestedInner.contains r)).length := by
  dsimp only [buildNestedAbsList]
  suffices hgen : ∀ (rs : List RegionVar),
      (rs.flatMap fun ρ =>
        let id_main := (lookupRegionAbsId? (absIds.zip regions) ρ).getD 0
        if nestedInner.contains ρ then
          let id_pipe := (lookupRegionAbsId? (pipeIds.zip nestedInner) ρ).getD 0
          let pipeWaits := (outerOf ρ).filterMap (lookupRegionAbsId? (absIds.zip regions))
          [ RegionAbs.mk id_pipe [ρ] (pipeVals ρ) (pipeProjs ρ) pipeWaits [(id_main, pipeChildTys ρ)] noPureShr,
            RegionAbs.mk id_main [ρ] (mainVals ρ) (mainProjs ρ) [id_pipe] [] noPureShr ]
        else
          let outEdges := (nestedInner.filter (fun r_in => (outerOf r_in).contains ρ)).filterMap fun r_in =>
            (lookupRegionAbsId? (pipeIds.zip nestedInner) r_in).map fun id_p => (id_p, outerEdgeTys ρ r_in)
          [ RegionAbs.mk id_main [ρ] (mainVals ρ) (mainProjs ρ) [] outEdges noPureShr ]).length =
        rs.length + (rs.filter (fun r => nestedInner.contains r)).length from hgen regions
  intro rs
  induction rs with
  | nil => simp
  | cons r rs ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons, List.filter_cons]
    by_cases hc : nestedInner.contains r = Bool.true
    · simp only [hc, ↓reduceIte, List.length_cons, List.length_nil] at ih ⊢; omega
    · simp only [hc, Bool.false_eq_true, ↓reduceIte, List.length_cons, List.length_nil] at ih ⊢; omega

private theorem concreteProjShr_perm_mk {γt : LLBC.ThreadId} {r : RegionVar} :
    ∀ {xs ys : List (Ty × LLBC.Val)}, xs.Perm ys →
      concreteProjShr (GF := GF) γt r xs ⊣⊢ concreteProjShr γt r ys
  | _, _, .nil => .rfl
  | _, _, .cons x h => BI.sep_congr .rfl (concreteProjShr_perm_mk h)
  | _, _, .swap x' y' l => by
    dsimp only [concreteProjShr]
    exact BI.sep_assoc.symm.trans ((BI.sep_congr BI.sep_comm .rfl).trans BI.sep_assoc)
  | _, _, .trans h₁ h₂ => (concreteProjShr_perm_mk h₁).trans (concreteProjShr_perm_mk h₂)

private theorem concreteAbsInterpMainNestedG_perm_projShrOut_mk {γt : LLBC.ThreadId} {E : CoPset}
    {remAbs : RegionVar → List DataVal → IProp GF} {remAbsShr : RegionVar → IProp GF} {r : RegionVar}
    {loansIn : List (LLBC.Loan × Ty)} {projMutIn projShrIn : List (Ty × LLBC.Val)}
    {remTysLen : Nat} {borrowsOut : List (LLBC.Loan × Ty)}
    {projMutOut ps₁ ps₂ : List (Ty × LLBC.Val)}
    {shrIn shrOut : List (LLBC.Loan × ShrFrac × LLBC.Val)} {v_back : BackClosure Eff} {pureShr : Bool}
    (hperm : ps₁.Perm ps₂) :
    ConcreteAbsInterpMainNestedG (GF := GF) γt E remAbs remAbsShr r loansIn projMutIn projShrIn remTysLen
        borrowsOut projMutOut ps₁ shrIn shrOut v_back pureShr ⊢
      ConcreteAbsInterpMainNestedG γt E remAbs remAbsShr r loansIn projMutIn projShrIn remTysLen
        borrowsOut projMutOut ps₂ shrIn shrOut v_back pureShr := by
  dsimp only [ConcreteAbsInterpMainNestedG]
  iintro H
  isplit
  · iintro %hp Hshr_in Hps_in HremShr
    ihave H1 := BI.and_elim_l $$ H
    ihave Hout := H1 $$ %hp Hshr_in Hps_in HremShr
    imod Hout
    icases Hout with ⟨Hshr_out, Hps_out⟩
    imodintro
    isplitl [Hshr_out]
    · iexact Hshr_out
    · iapply (concreteProjShr_perm_mk hperm).1 $$ Hps_out
  · iintro %mainIns %Φ_p %Ψ_k %hlen Hwp Hloans Hpm Hrem HremShr Hshr_in Hps_in
    ihave H2 := BI.and_elim_r $$ H
    ihave Hout := H2 $$ %mainIns %Φ_p %Ψ_k %hlen Hwp Hloans Hpm Hrem HremShr Hshr_in Hps_in
    imod Hout
    icases Hout with ⟨%mainOuts, %hlen_out, HΨ, Hkp, Hpm_out, Hshr_out, Hps_out⟩
    imodintro
    iexists mainOuts
    isplitl []
    · ipureintro; exact hlen_out
    · isplitl [HΨ]; · iexact HΨ
      isplitl [Hkp]; · iexact Hkp
      isplitl [Hpm_out]; · iexact Hpm_out
      isplitl [Hshr_out]; · iexact Hshr_out
      · iapply (concreteProjShr_perm_mk hperm).1 $$ Hps_out

private theorem flatMap_append_perm_mk {α β : Type _} (f g : α → List β) :
    ∀ (xs : List α), (xs.flatMap fun x => f x ++ g x).Perm (xs.flatMap f ++ xs.flatMap g)
  | [] => .nil
  | x :: xs => by
    simp only [List.flatMap_cons, List.append_assoc]
    have ih := flatMap_append_perm_mk f g xs
    have h1 := ih.append_left (g x)
    have h2 : (g x ++ (xs.flatMap f ++ xs.flatMap g)).Perm (xs.flatMap f ++ (g x ++ xs.flatMap g)) :=
      List.perm_append_comm_assoc _ _ _
    exact (h1.trans h2).append_left (f x)

private theorem activeBorrowMutTys_countBorrowMut_pos_mk {ℓ : Loan} :
    ∀ {v : Val} {τ : Ty}, (ℓ, τ) ∈ activeBorrowMutTys v → 1 ≤ v.countBorrowMut ℓ := by
  intro v
  induction v with
  | borrowMut ℓ' v _ =>
    intro τ hm
    simp only [activeBorrowMutTys, List.mem_singleton] at hm
    cases hm; simp [Val.countBorrowMut]
  | loanShr _ v ih =>
    intro τ hm; exact ih hm
  | pair v₀ v₁ ih0 ih1 =>
    intro τ hm
    simp only [activeBorrowMutTys, List.mem_append] at hm
    rcases hm with h0 | h1
    · have := ih0 h0; simp only [Val.countBorrowMut]; omega
    · have := ih1 h1; simp only [Val.countBorrowMut]; omega
  | left v _ ih =>
    intro τ hm; have := ih hm; simp only [Val.countBorrowMut]; exact this
  | right v _ ih =>
    intro τ hm; have := ih hm; simp only [Val.countBorrowMut]; exact this
  | lit _ | ignored _ | rawPtr _ _ _ | bot _ | loanMut _ _
  | borrowShr _ _ | borrowRes _ _ | sym _ _ | symB _ _ =>
    intro τ hm; simp [activeBorrowMutTys] at hm

private theorem projInput_vals_countBorrowMut_pos_mk {Ω : State} {r : RegionVar}
    {ℓ : Loan} :
    ∀ {v : Val} {τ : Ty} {vals : List Val} {projs : List AbsProj},
      ProjInput Ω r v τ vals projs →
      (∃ w ∈ vals, 1 ≤ w.countBorrowMut ℓ) →
      1 ≤ v.countBorrowMut ℓ
  | _, _, _, _, .ignore _, ⟨_, hw, _⟩ => by cases hw
  | _, _, _, _, .shared _, ⟨w, hw, hc⟩ => by
    simp only [List.mem_singleton] at hw; subst hw; exact hc
  | _, _, _, _, .sharedOpaque _ _ _ _ _, ⟨w, hw, hc⟩ => by
    split at hw
    · simp only [List.mem_singleton] at hw; subst hw; exact hc
    · cases hw
  | _, _, _, _, .sharedNested _ hunf _ _ hinner, ⟨w, hw, hc⟩ => by
    rcases List.mem_append.mp hw with hw_l | hw_in
    · split at hw_l
      · simp only [List.mem_singleton] at hw_l; subst hw_l; simp [Val.countBorrowMut] at hc
      · cases hw_l
    · have h0 := (projInput_hasMutBorrows_false_no_mut hinner
        (Ty.canUnfoldShared_hasMutBorrows_false hunf)).2.1 w hw_in ℓ
      omega
  | _, _, _, _, .symProj _ _ _ _ _, ⟨_, hw, _⟩ => by cases hw
  | _, _, _, _, .«mut» _, ⟨w, hw, hc⟩ => by
    simp only [List.mem_singleton] at hw; subst hw
    simp only [Val.countBorrowMut] at hc ⊢
    omega
  | _, _, _, _, .pair h₀ h₁, ⟨w, hw, hc⟩ => by
    simp only [List.mem_append] at hw
    simp only [Val.countBorrowMut]
    rcases hw with h0 | h1
    · have := projInput_vals_countBorrowMut_pos_mk h₀ ⟨w, h0, hc⟩; omega
    · have := projInput_vals_countBorrowMut_pos_mk h₁ ⟨w, h1, hc⟩; omega
  | _, _, _, _, .sumLeft h _ _, ⟨w, hw, hc⟩ => by
    simp only [Val.countBorrowMut]
    exact projInput_vals_countBorrowMut_pos_mk h ⟨w, hw, hc⟩
  | _, _, _, _, .sumRight h _ _, ⟨w, hw, hc⟩ => by
    simp only [Val.countBorrowMut]
    exact projInput_vals_countBorrowMut_pos_mk h ⟨w, hw, hc⟩

private theorem projInputNested_vals_countBorrowMut_pos_mk {Ω : State} {r : RegionVar}
    {ℓ : Loan} :
    ∀ {allowAny : Bool} {v : Val} {τ : Ty} {dir nest : List Val} {projs pipe : List AbsProj},
      ProjInputNested Ω r allowAny v τ dir nest projs pipe →
      (∃ w ∈ dir ++ nest, 1 ≤ w.countBorrowMut ℓ) →
      1 ≤ v.countBorrowMut ℓ
  | _, _, _, _, _, _, _, .base h, ⟨w, hw, hc⟩ => by
    simp only [List.append_nil] at hw
    exact projInput_vals_countBorrowMut_pos_mk h ⟨w, hw, hc⟩
  | _, _, _, _, _, _, _, .pair h₀ h₁, ⟨w, hw, hc⟩ => by
    simp only [List.mem_append] at hw
    simp only [Val.countBorrowMut]
    rcases hw with (h | h) | (h | h)
    · have := projInputNested_vals_countBorrowMut_pos_mk h₀ ⟨w, List.mem_append_left _ h, hc⟩; omega
    · have := projInputNested_vals_countBorrowMut_pos_mk h₁ ⟨w, List.mem_append_left _ h, hc⟩; omega
    · have := projInputNested_vals_countBorrowMut_pos_mk h₀ ⟨w, List.mem_append_right _ h, hc⟩; omega
    · have := projInputNested_vals_countBorrowMut_pos_mk h₁ ⟨w, List.mem_append_right _ h, hc⟩; omega
  | _, _, _, _, _, _, _, .sumLeft h _ _, ⟨w, hw, hc⟩ => by
    simp only [Val.countBorrowMut]
    exact projInputNested_vals_countBorrowMut_pos_mk h ⟨w, hw, hc⟩
  | _, _, _, _, _, _, _, .sumRight h _ _, ⟨w, hw, hc⟩ => by
    simp only [Val.countBorrowMut]
    exact projInputNested_vals_countBorrowMut_pos_mk h ⟨w, hw, hc⟩
  | _, _, _, _, _, _, _, .mutNested _ _ _ h, ⟨w, hw, hc⟩ => by
    simp only [Val.countBorrowMut]
    rcases List.mem_append.mp hw with hw_d | hw_n
    · split at hw_d
      · simp only [List.mem_singleton] at hw_d; subst hw_d
        simp only [Val.countBorrowMut] at hc
        omega
      · cases hw_d
    · split at hw_n
      · cases hw_n
      · have := projInputNested_vals_countBorrowMut_pos_mk h ⟨w, hw_n, hc⟩; omega
  | _, _, _, _, _, _, _, .symProjInner _ _ _ _, ⟨_, hw, _⟩ => by cases hw

private theorem projInputsNested_vals_countBorrowMut_pos_mk {Ω : State} {r : RegionVar}
    {ℓ : Loan} :
    ∀ {vs : List Val} {τs : List Ty} {dir nest : List Val} {projs pipe : List AbsProj},
      ProjInputsNested Ω r vs τs dir nest projs pipe →
      (∃ w ∈ dir ++ nest, 1 ≤ w.countBorrowMut ℓ) →
      1 ≤ (vs.map (Val.countBorrowMut ℓ)).sum
  | _, _, _, _, _, _, .nil, ⟨_, hw, _⟩ => by cases hw
  | _, _, _, _, _, _, .cons hh ht, ⟨w, hw, hc⟩ => by
    simp only [List.map_cons, List.sum_cons]
    simp only [List.mem_append] at hw
    rcases hw with (h | h) | (h | h)
    · have := projInputNested_vals_countBorrowMut_pos_mk hh ⟨w, List.mem_append_left _ h, hc⟩; omega
    · have := projInputsNested_vals_countBorrowMut_pos_mk ht ⟨w, List.mem_append_left _ h, hc⟩; omega
    · have := projInputNested_vals_countBorrowMut_pos_mk hh ⟨w, List.mem_append_right _ h, hc⟩; omega
    · have := projInputsNested_vals_countBorrowMut_pos_mk ht ⟨w, List.mem_append_right _ h, hc⟩; omega

private theorem regionAbsLoanMutTys_containsLoan_mk {A : RegionAbs} {ℓ : Loan} {τ : Ty}
    (hm : (ℓ, τ) ∈ regionAbsLoanMutTys A) : A.containsLoanMut ℓ = Bool.true := by
  dsimp only [regionAbsLoanMutTys] at hm
  obtain ⟨w, hw, hwm⟩ := List.mem_flatMap.mp hm
  refine List.any_eq_true.mpr ⟨w, hw, ?_⟩
  clear hw
  induction w with
  | loanMut ℓ' _ =>
    simp only [activeLoanMutTys, List.mem_singleton] at hwm
    cases hwm; simp [Val.containsLoanMut]
  | pair v₀ v₁ ih0 ih1 =>
    simp only [activeLoanMutTys, List.mem_append] at hwm
    simp only [Val.containsLoanMut, Bool.or_eq_true]
    exact hwm.elim (fun h => .inl (ih0 h)) (fun h => .inr (ih1 h))
  | left v _ ih => exact ih hwm
  | right v _ ih => exact ih hwm
  | loanShr _ _ ih => exact ih hwm
  | borrowMut _ _ ih => exact ih hwm
  | lit _ | ignored _ | rawPtr _ _ _ | bot _
  | borrowShr _ _ | borrowRes _ _ | sym _ _ | symB _ _ =>
    simp [activeLoanMutTys] at hwm

private theorem mkNested_ctx_old
    {Ω₀ Ω_n : State} {args : List Operand} {argVals : List Val}
    {fd : FunDecl} {absIds pipeIds : List AbsId}
    {A_in_dir A_in_nest : RegionVar → List Val}
    {A_in_p P_in : RegionVar → List AbsProj}
    {muts : List RetMutLeafN}
    {ctx : NestedResCtx GF}
    {resBor : LLBC.Loan → LLBC.Val → ShrList → IProp GF}
    {resLoan : LLBC.Loan → LLBC.Val → ShrList → DataVal → IProp GF}
    {remAbs : RegionVar → List DataVal → IProp GF}
    {remAbsShr : RegionVar → IProp GF}
    {outerChildEdgeShr : RegionVar → RegionVar → IProp GF}
    {L' : Loan → LLBC.Loan}
    {inBorLoans : List Loan} {childSlotPairs : List (Loan × SlotKey)}
    (hΩ₀ : PartialStateWF Ω₀) (hwaits₀ : Ω₀.WaitsOnWF) (hpend₀ : Ω₀.PendingProjWF)
    (hΩ_n_abs_eq : Ω_n.abs = Ω₀.abs)
    (hargs : EvalArgs .llbcSharp Ω₀ args argVals Ω_n)
    (hfresh_ids : ∀ id ∈ absIds ++ pipeIds, Ω_n.FreshAbsId id)
    (hm_info : ∀ m ∈ muts, m.ρ ∈ fd.retTy.allRegions ∧ Ω_n.FreshLoan m.ℓ_out)
    (hsub_ni : ∀ r ∈ nestedInnerRegionsOf fd.regions (fd.params.map Prod.snd) fd.retTy, r ∈ fd.regions)
    (hpin_nested : ∀ r ∈ fd.regions,
      ProjInputsNested Ω_n r argVals (fd.params.map Prod.snd)
        (A_in_dir r) (A_in_nest r) (A_in_p r) (P_in r))
    (hinBor_sub : ∀ ℓ ∈ inBorLoans,
      (∃ r ∈ fd.regions, ∃ p ∈ (A_in_dir r).flatMap activeBorrowMutTys, p.1 = ℓ) ∨
      (∃ r ∈ nestedInnerRegionsOf fd.regions (fd.params.map Prod.snd) fd.retTy,
        ∃ p ∈ P_in r, ∃ τ R, p = .pendingProjLoans ℓ τ R))
    (hchildPairs_sub : ∀ p ∈ childSlotPairs, p.1 ∈ muts.map RetMutLeafN.ℓ_out) :
    let ctx' := callNestedCtxExt ctx resBor resLoan remAbs remAbsShr outerChildEdgeShr
      L' fd absIds pipeIds inBorLoans childSlotPairs muts
    ∀ A ∈ Ω_n.abs,
      (∀ ℓ τ, (ℓ, τ) ∈ regionAbsBorrowMutTys A → isNestedMutSlot τ = Bool.true →
        ctx'.resBor ℓ = ctx.resBor ℓ) ∧
      (∀ ℓ τ R, .pendingProjLoans ℓ τ R ∈ A.projs → ctx'.resBor ℓ = ctx.resBor ℓ) ∧
      (∀ ℓ τ, (ℓ, τ) ∈ regionAbsLoanMutTys A → isNestedMutSlot τ = Bool.true →
        ctx'.resLoan ℓ = ctx.resLoan ℓ) ∧
      (∀ ℓ τ R, .pendingProjBorrows ℓ τ R ∈ A.projs →
        ctx'.resLoan ℓ = ctx.resLoan ℓ ∧ ctx'.loanChildSlot? ℓ = ctx.loanChildSlot? ℓ) ∧
      ctx'.consumers A.absId = ctx.consumers A.absId ∧
      (∀ cid, ctx'.edgeChildTys A.absId cid = ctx.edgeChildTys A.absId cid) ∧
      (∀ pid ∈ A.waitsOn, ctx'.edgeChildTys pid A.absId = ctx.edgeChildTys pid A.absId) ∧
      (∀ cid ∈ ctx.consumers A.absId, ∀ v, ctx'.remAbs A.absId cid v = ctx.remAbs A.absId cid v) ∧
      (∀ pid ∈ A.waitsOn, ∀ v, ctx'.remAbs pid A.absId v = ctx.remAbs pid A.absId v) ∧
      (∀ cid ∈ ctx.consumers A.absId, ctx'.remAbsShr A.absId cid = ctx.remAbsShr A.absId cid) ∧
      (∀ pid ∈ A.waitsOn, ctx'.remAbsShr pid A.absId = ctx.remAbsShr pid A.absId) := by
  intro ctx' A hA
  have hwaits_n : Ω_n.WaitsOnWF := ⟨fun C hC w hw => by
    obtain ⟨B, hB, rfl⟩ := hwaits₀.targets_exist C (hΩ_n_abs_eq ▸ hC) w hw
    exact ⟨B, hΩ_n_abs_eq ▸ hB, rfl⟩,
    fun C hC => hwaits₀.irrefl C (hΩ_n_abs_eq ▸ hC),
    fun C hC => hwaits₀.nodup C (hΩ_n_abs_eq ▸ hC),
    let ⟨rank, hrk⟩ := hwaits₀.acyclic; ⟨rank, fun C hC w hw => hrk C (hΩ_n_abs_eq ▸ hC) w hw⟩⟩
  have hpend_n : Ω_n.PendingProjWF := EvalArgs.preserves_pendingProjWF_nl hargs hpend₀
  have hnot_aid : A.absId ∉ absIds ++ pipeIds := fun hm =>
    hfresh_ids A.absId hm ⟨A, hA, rfl⟩
  have hnot_aid_a : A.absId ∉ absIds := fun hm => hnot_aid (List.mem_append_left _ hm)
  have hnot_aid_p : A.absId ∉ pipeIds := fun hm => hnot_aid (List.mem_append_right _ hm)
  have hnot_cid : ∀ cid ∈ A.waitsOn, cid ∉ absIds ++ pipeIds := fun cid hcid hm => by
    obtain ⟨B, hB, rfl⟩ := hwaits_n.targets_exist A hA cid hcid
    exact hfresh_ids B.absId hm ⟨B, hB, rfl⟩
  have hinBor_pos : ∀ ℓ, ℓ ∈ inBorLoans → 1 ≤ (argVals.map (Val.countBorrowMut ℓ)).sum := fun ℓ hℓ => by
    rcases hinBor_sub ℓ hℓ with ⟨r, hr, p, hp, rfl⟩ | ⟨r, hr, p, hp, τ, R, rfl⟩
    · exact projInputsNested_bor_dir_or_pipe_sum_pos (hpin_nested r hr) (.inl ⟨p, hp, rfl⟩)
    · exact projInputsNested_bor_dir_or_pipe_sum_pos (hpin_nested r (hsub_ni r hr))
        (.inr ⟨.pendingProjLoans ℓ τ R, hp, τ, R, rfl⟩)
  have hnot_inBor_abs_bor : ∀ ℓ τ, (ℓ, τ) ∈ regionAbsBorrowMutTys A → ℓ ∉ inBorLoans := fun ℓ τ hbm hm => by
    have hpos := hinBor_pos ℓ hm
    rcases (EvalArgs.borrowMut_inv_cw_nl hΩ₀ hargs ℓ).1 with ⟨hz, _⟩ | ⟨_, hz⟩
    · obtain ⟨w, hw, hwm⟩ := List.mem_flatMap.mp hbm
      have h1 : 1 ≤ w.countBorrowMut ℓ := activeBorrowMutTys_countBorrowMut_pos_mk hwm
      have h0 := absSumCnt_mem_eq_zero_loc hz.2 A hA w hw
      omega
    · omega
  have hnot_inBor_pend : ∀ ℓ τ R, .pendingProjLoans ℓ τ R ∈ A.projs → ℓ ∉ inBorLoans := fun ℓ τ R hp hm => by
    have hpos := hinBor_pos ℓ hm
    rcases (EvalArgs.borrowMut_inv_cw_nl hΩ₀ hargs ℓ).1 with ⟨hz, _⟩ | ⟨_, hz⟩
    · exact pendingProjWF_no_pendingProjLoans_of_isZero hpend_n hz A hA τ R hp
    · omega
  have hnot_muts_loan : ∀ ℓ τ, (ℓ, τ) ∈ regionAbsLoanMutTys A → ℓ ∉ muts.map RetMutLeafN.ℓ_out :=
    fun ℓ τ hlm hm => by
      obtain ⟨m, hm_m, rfl⟩ := List.mem_map.mp hm
      exact (hm_info m hm_m).2 (State.containsLoan_of_containsLoanMut
        (.inr ⟨A, hA, regionAbsLoanMutTys_containsLoan_mk hlm⟩))
  have hnot_muts_pend : ∀ ℓ τ R, .pendingProjBorrows ℓ τ R ∈ A.projs → ℓ ∉ muts.map RetMutLeafN.ℓ_out :=
    fun ℓ τ R hp hm => by
      obtain ⟨m, hm_m, rfl⟩ := List.mem_map.mp hm
      exact pendingProjWF_no_pendingProjBorrows_of_freshLoan hpend_n (hm_info m hm_m).2 A hA τ R hp
  have hnot_pairs_pend : ∀ ℓ τ R, .pendingProjBorrows ℓ τ R ∈ A.projs → ℓ ∉ childSlotPairs.map Prod.fst :=
    fun ℓ τ R hp hm => by
      obtain ⟨p, hp_m, rfl⟩ := List.mem_map.mp hm
      exact hnot_muts_pend _ τ R hp (hchildPairs_sub p hp_m)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro ℓ τ hbm _
    dsimp only [ctx', callNestedCtxExt]
    simp [hnot_inBor_abs_bor ℓ τ hbm]
  · intro ℓ τ R hp
    dsimp only [ctx', callNestedCtxExt]
    simp [hnot_inBor_pend ℓ τ R hp]
  · intro ℓ τ hlm _
    dsimp only [ctx', callNestedCtxExt]
    rw [find?_muts_none_mk (hnot_muts_loan ℓ τ hlm)]
  · intro ℓ τ R hp
    dsimp only [ctx', callNestedCtxExt]
    rw [find?_muts_none_mk (hnot_muts_pend ℓ τ R hp), find?_pairs_none_mk (hnot_pairs_pend ℓ τ R hp)]
    exact ⟨rfl, rfl⟩
  · dsimp only [ctx', callNestedCtxExt]
    rw [find?_zip_fst_none_mk hnot_aid_p, find?_zip_fst_none_mk hnot_aid_a]
  · intro cid; dsimp only [ctx', callNestedCtxExt]
    rw [find?_zip_fst_none_mk hnot_aid_p, find?_zip_fst_none_mk hnot_aid_a]
  · intro pid hpid; dsimp only [ctx', callNestedCtxExt]
    have hna := hnot_cid pid hpid
    rw [find?_zip_fst_none_mk fun hm => hna (List.mem_append_right _ hm),
      find?_zip_fst_none_mk fun hm => hna (List.mem_append_left _ hm)]
  · intro cid _ v; dsimp only [ctx', callNestedCtxExt]
    rw [find?_zip_fst_none_mk hnot_aid_p, find?_zip_fst_none_mk hnot_aid_a]
  · intro pid hpid v; dsimp only [ctx', callNestedCtxExt]
    have hna := hnot_cid pid hpid
    rw [find?_zip_fst_none_mk fun hm => hna (List.mem_append_right _ hm),
      find?_zip_fst_none_mk fun hm => hna (List.mem_append_left _ hm)]
  · intro cid _; dsimp only [ctx', callNestedCtxExt]
    rw [find?_zip_fst_none_mk hnot_aid_p, find?_zip_fst_none_mk hnot_aid_a]
  · intro pid hpid; dsimp only [ctx', callNestedCtxExt]
    have hna := hnot_cid pid hpid
    rw [find?_zip_fst_none_mk fun hm => hna (List.mem_append_right _ hm),
      find?_zip_fst_none_mk fun hm => hna (List.mem_append_left _ hm)]

private def mkNested_rsArgs
    (L L' : Loan → LLBC.Loan) (S' : ShrCtx) (S_sym_in S_sym' : SymCtx)
    (fd : FunDecl) (argVals : List Val) (arg_llbcs : List LLBC.Val)
    (absIds pipeIds : List AbsId)
    (A_in A_out : RegionVar → List Val × List AbsProj)
    (A_in_dir A_in_nest : RegionVar → List Val)
    (P_in P_out : RegionVar → List AbsProj)
    (v_out : Val) (v_ret_llbc : LLBC.Val) (hv_ret : DataVal)
    (muts : List RetMutLeafN) (shrs : List RetShrLeafN)
    (syms : List RetSymLeafN) (symBs : List RetSymBLeafN)
    (inShrs : List (RegionVar × Loan × PosFrac × LLBC.Val))
    (symShrs allShrs shrRets : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val)) :
    NestedCallRsArgs :=
  { L := L, L' := L', S' := S', S_sym := S_sym_in, S_sym' := S_sym',
    absIds := absIds, pipeIds := pipeIds, fd := fd, arg_llbcs := arg_llbcs,
    A_in := fun r => if r ∈ fd.regions then A_in r else ([], []),
    A_out := A_out,
    A_in_dir := fun r => if r ∈ fd.regions then A_in_dir r else [],
    A_in_nest := fun r => if r ∈ fd.regions then A_in_nest r else [],
    P_in := P_in, P_out := P_out, v_out := v_out, v_ret_llbc := v_ret_llbc, hv_ret := hv_ret,
    muts := muts, shrs := shrs, syms := syms, symBs := symBs,
    inShrs := inShrs, symShrs := symShrs, allShrs := allShrs, shrRets := shrRets,
    nestedInner := nestedInnerRegionsOf fd.regions (fd.params.map Prod.snd) fd.retTy,
    outerOf := outerRegionsOfInnerTys (fd.params.map Prod.snd) fd.retTy,
    loansInOf := fun r => llbcLoansAt r fd.retTy v_ret_llbc,
    projMutInDirOf := fun r => llbcMutProjSlotsAt r fd.retTy v_ret_llbc,
    projMutInNestOf := fun r => llbcNestedRetMutProjSlotsAt r fd.retTy v_ret_llbc,
    projShrInDirOf := fun r => adtShrSlotsAt r fd.retTy v_ret_llbc,
    projShrInNestOf := fun r => llbcNestedAdtShrSlotsAt r fd.retTy v_ret_llbc,
    borrowsOutOf := fun r => llbcBorrowsOutListAtNested r fd.params arg_llbcs,
    projMutOutDirOf := fun r => (fd.params.zip arg_llbcs).flatMap fun q => llbcMutProjSlotsAt r q.1.2 q.2,
    projMutOutNestConcOf := fun r =>
      (fd.params.zip (argVals.zip arg_llbcs)).flatMap fun q => llbcNestedParamMutSlotsConcrete r q.1.2 q.2.1 q.2.2,
    projMutOutNestSymOf := fun r =>
      (fd.params.zip (argVals.zip arg_llbcs)).flatMap fun q => llbcNestedParamMutSlotsSym r q.1.2 q.2.1 q.2.2,
    projMutOutNestOf := fun r =>
      (fd.params.zip arg_llbcs).flatMap fun q => llbcNestedParamMutSlotsAt r q.1.2 q.2,
    projShrOutDirOf := fun r =>
      (fd.params.zip arg_llbcs).flatMap fun q => adtShrSlotsAt r q.1.2 q.2,
    projShrOutNestOf := fun r =>
      (fd.params.zip arg_llbcs).flatMap fun q => llbcNestedAdtShrSlotsAt r q.1.2 q.2 }

private theorem bindCallBacks_of_map_absId {As₁ As₂ : List RegionAbs} {bs : List (BackClosure Eff)}
    {ρ : SemEnv Eff} (hmap : As₁.map RegionAbs.absId = As₂.map RegionAbs.absId) :
    bindCallBacks As₁ bs ρ = bindCallBacks As₂ bs ρ := by
  induction As₁ generalizing As₂ bs ρ with
  | nil => cases As₂ with | nil => rfl | cons _ _ => cases hmap
  | cons A₁ As₁ ih =>
    cases As₂ with
    | nil => cases hmap
    | cons A₂ As₂ =>
      cases bs with
      | nil => rfl
      | cons b bs =>
        simp only [List.map_cons, List.cons.injEq] at hmap
        simp only [bindCallBacks, hmap.1]
        exact ih hmap.2

private theorem mkNested_hback_all
    {fd : FunDecl} {absIds pipeIds : List AbsId}
    {P_in P_out : RegionVar → List AbsProj}
    {A_in A_out : RegionVar → List Val × List AbsProj}
    {pipeChildTys : RegionVar → List DataTy}
    {outerEdgeTys : RegionVar → RegionVar → List DataTy}
    {noPureShr : Bool}
    {As : List RegionAbs} {v_exp : Val} {hv_ret : DataVal}
    {backHVs : List (BackClosure Eff)} {ρ_n ρ_backs : SemEnv Eff}
    (hndR : fd.regions.Nodup)
    (hsub_ni : ∀ r ∈ nestedInnerRegionsOf fd.regions (fd.params.map Prod.snd) fd.retTy, r ∈ fd.regions)
    (hndNI : (nestedInnerRegionsOf fd.regions (fd.params.map Prod.snd) fd.retTy).Nodup)
    (hlenA : absIds.length = fd.regions.length)
    (hlenP : pipeIds.length = (nestedInnerRegionsOf fd.regions (fd.params.map Prod.snd) fd.retTy).length)
    (hnd_ids : (absIds ++ pipeIds).Nodup)
    (hback_len : backHVs.length = fd.regions.length +
      (fd.regions.filter (fun r => (nestedInnerRegionsOf fd.regions (fd.params.map Prod.snd) fd.retTy).contains r)).length)
    (hbind_backs : bindCallBacksNestedAux fd fd.regions As backHVs ρ_n = some ρ_backs)
    (hAs_eq : As = buildNestedAbsList fd.regions
      (nestedInnerRegionsOf fd.regions (fd.params.map Prod.snd) fd.retTy)
      absIds pipeIds (outerRegionsOfInnerTys (fd.params.map Prod.snd) fd.retTy)
      (fun _ => []) (fun r => P_in r ++ P_out r)
      (fun r => (A_in r).1 ++ (A_out r).1) (fun r => (A_in r).2 ++ (A_out r).2)
      pipeChildTys outerEdgeTys noPureShr) :
    let nestedInner := nestedInnerRegionsOf fd.regions (fd.params.map Prod.snd) fd.retTy
    let ρ_abs := SemEnv.bindValSyms v_exp hv_ret ρ_backs
    ∀ entry ∈ pairRegionsWithNestedBacks fd.regions nestedInner backHVs,
      let aid_m := (lookupRegionAbsId? (absIds.zip fd.regions) entry.1).getD 0
      let aid_p := (lookupRegionAbsId? (pipeIds.zip nestedInner) entry.1).getD 0
      if entry.2.1 then
        match entry.2.2 with
        | [bp, bm] =>
          let A_m : RegionAbs := ⟨aid_m, [entry.1], (A_in entry.1).1 ++ (A_out entry.1).1,
            (A_in entry.1).2 ++ (A_out entry.1).2, [aid_p], [], noPureShr⟩
          let srcTys := fd.mainOutDataTysAt entry.1
          let tgtTys := A_m.allOutSlotData.map Prod.snd
          ρ_abs.getBack aid_p = some bp ∧
          ρ_abs.getBack aid_m = some
            (if srcTys == tgtTys then bm else wrapNestedMainBack srcTys tgtTys bm)
        | _ => False
      else
        match entry.2.2 with
        | [bm] => ρ_abs.getBack aid_m = some bm
        | _ => False := by
  intro nestedInner ρ_abs entry hentry
  have hni_fd : fd.nestedInnerRegions = nestedInner := funDecl_nestedInnerRegions_eq fd
  have hAs_fd : As = buildNestedAbsList fd.regions fd.nestedInnerRegions absIds pipeIds
      (outerRegionsOfInnerTys (fd.params.map Prod.snd) fd.retTy)
      (fun _ => []) (fun r => P_in r ++ P_out r)
      (fun r => (A_in r).1 ++ (A_out r).1) (fun r => (A_in r).2 ++ (A_out r).2)
      pipeChildTys outerEdgeTys noPureShr := by
    simpa [hni_fd] using hAs_eq
  have hbind_fd : bindCallBacksNestedAux fd fd.regions
      (buildNestedAbsList fd.regions fd.nestedInnerRegions absIds pipeIds
        (outerRegionsOfInnerTys (fd.params.map Prod.snd) fd.retTy)
        (fun _ => []) (fun r => P_in r ++ P_out r)
        (fun r => (A_in r).1 ++ (A_out r).1) (fun r => (A_in r).2 ++ (A_out r).2)
        pipeChildTys outerEdgeTys noPureShr) backHVs ρ_n = some ρ_backs :=
    hAs_fd ▸ hbind_backs
  have hb0 := bindCallBacksNestedAux_buildNestedAbsList_hback (fd := fd)
    hndR (hni_fd ▸ hsub_ni) (hni_fd ▸ hndNI) hlenA (hni_fd ▸ hlenP) hnd_ids
    backHVs ρ_n ρ_backs (hni_fd ▸ hback_len) hbind_fd entry (hni_fd ▸ hentry)
  dsimp only at hb0 ⊢
  cases h21 : entry.2.1 <;> simp only [h21, ↓reduceIte, Bool.false_eq_true] at hb0 ⊢
  · cases h22 : entry.2.2 with
    | nil => simp [h22] at hb0
    | cons bm rest =>
      cases rest with
      | nil =>
        simp only [h22] at hb0 ⊢
        change (SemEnv.bindValSyms v_exp hv_ret ρ_backs).getBack _ = some bm
        rw [getBack_bindValSyms]; exact hb0
      | cons _ _ => simp [h22] at hb0
  · cases h22 : entry.2.2 with
    | nil => simp [h22] at hb0
    | cons bp rest =>
      cases rest with
      | nil => simp [h22] at hb0
      | cons bm rest2 =>
        cases rest2 with
        | nil =>
          simp only [h22] at hb0 ⊢
          have hb0' : ρ_backs.getBack ((lookupRegionAbsId? (pipeIds.zip nestedInner) entry.1).getD 0) = some bp ∧
              ρ_backs.getBack ((lookupRegionAbsId? (absIds.zip fd.regions) entry.1).getD 0) = some
                (let A_m : RegionAbs := ⟨(lookupRegionAbsId? (absIds.zip fd.regions) entry.1).getD 0, [entry.1],
                  (A_in entry.1).1 ++ (A_out entry.1).1, (A_in entry.1).2 ++ (A_out entry.1).2,
                  [(lookupRegionAbsId? (pipeIds.zip nestedInner) entry.1).getD 0], [], noPureShr⟩
                 let srcTys := fd.mainOutDataTysAt entry.1
                 let tgtTys := A_m.allOutSlotData.map Prod.snd
                 if srcTys == tgtTys then bm else wrapNestedMainBack srcTys tgtTys bm) := by
            simpa [hni_fd] using hb0
          refine ⟨?_, ?_⟩
          · change (SemEnv.bindValSyms v_exp hv_ret ρ_backs).getBack _ = some bp
            rw [getBack_bindValSyms]; exact hb0'.1
          · change (SemEnv.bindValSyms v_exp hv_ret ρ_backs).getBack _ = some _
            rw [getBack_bindValSyms]; exact hb0'.2
        | cons _ _ => simp [h22] at hb0

private theorem ite_true_mk {α : Type _} {c : Prop} [Decidable c] (a b : α) (h : c) :
    (if c then a else b) = a := by
  split
  · rfl
  · contradiction

private theorem ite_false_mk {α : Type _} {c : Prop} [Decidable c] (a b : α) (h : ¬c) :
    (if c then a else b) = b := by
  split
  · contradiction
  · rfl

private def dataTyLeafCount : DataTy → Nat
  | .pair d₀ d₁ => dataTyLeafCount d₀ + dataTyLeafCount d₁
  | _ => 1

private theorem dataTyLeafCount_pos (d : DataTy) : 0 < dataTyLeafCount d := by
  induction d <;> simp [dataTyLeafCount] <;> omega

private theorem list_map_leafCount_sum_pos {α : Type _} (f : α → DataTy) :
    ∀ {xs : List α}, (xs.map (fun x => dataTyLeafCount (f x))).sum = 0 → xs = []
  | [], _ => rfl
  | x :: _, h => by
    simp only [List.map_cons, List.sum_cons] at h
    have hp := dataTyLeafCount_pos (f x)
    omega

private theorem tyFlattenTargetMatch_leafCount {r : RegionVar} :
    ∀ {τ : Ty} {ts : List DataTy},
      TyFlattenTargetMatch r τ ts →
      (ts.map dataTyLeafCount).sum = dataTyLeafCount (giveBackDataTy [r] τ)
  | _, _, .exact τ => by simp
  | .pair τ₀ τ₁, _, .pair hg₀ hg₁ h₀ h₁ => by
    cases hga : giveBackDataTy? [r] τ₀ <;> rw [hga] at hg₀
    · cases hg₀
    cases hgb : giveBackDataTy? [r] τ₁ <;> rw [hgb] at hg₁
    · cases hg₁
    have hgd : giveBackDataTy [r] (.pair τ₀ τ₁) =
        .pair (giveBackDataTy [r] τ₀) (giveBackDataTy [r] τ₁) := by
      simp [giveBackDataTy, giveBackDataTy?, combinePairBackTy, hga, hgb]
    rw [hgd, List.map_append, List.sum_append,
      tyFlattenTargetMatch_leafCount h₀, tyFlattenTargetMatch_leafCount h₁]
    rfl
  | .pair τ₀ τ₁, _, .pairLeft hg₀ hg₁ h₀ => by
    cases hga : giveBackDataTy? [r] τ₀ <;> rw [hga] at hg₀
    · cases hg₀
    have hgd : giveBackDataTy [r] (.pair τ₀ τ₁) = giveBackDataTy [r] τ₀ := by
      simp [giveBackDataTy, giveBackDataTy?, combinePairBackTy, hga, hg₁]
    rw [hgd]
    exact tyFlattenTargetMatch_leafCount h₀
  | .pair τ₀ τ₁, _, .pairRight hg₀ hg₁ h₁ => by
    cases hgb : giveBackDataTy? [r] τ₁ <;> rw [hgb] at hg₁
    · cases hg₁
    have hgd : giveBackDataTy [r] (.pair τ₀ τ₁) = giveBackDataTy [r] τ₁ := by
      simp [giveBackDataTy, giveBackDataTy?, combinePairBackTy, hg₀, hgb]
    rw [hgd]
    exact tyFlattenTargetMatch_leafCount h₁

private theorem tyFlattenTargetMatchList_leafCount {r : RegionVar} :
    ∀ {τs : List Ty} {ts : List DataTy},
      TyFlattenTargetMatchList r τs ts →
      (ts.map dataTyLeafCount).sum =
        (τs.map fun τ => dataTyLeafCount (giveBackDataTy [r] τ)).sum
  | _, _, .nil => rfl
  | _, _, .cons hm₀ hm₁ => by
    simp only [List.map_append, List.sum_append, List.map_cons, List.sum_cons]
    rw [tyFlattenTargetMatch_leafCount hm₀, tyFlattenTargetMatchList_leafCount hm₁]

private theorem llbcMutProjSlotsAt_leafCount_le (r : RegionVar) :
    ∀ (τ : Ty) (v_llbc : LLBC.Val),
      ((llbcMutProjSlotsAt r τ v_llbc).map fun q => dataTyLeafCount (giveBackDataTy [r] q.1)).sum ≤
        ((τ.projMutDataTysAt r).map dataTyLeafCount).sum ∧
      (((llbcMutProjSlotsAt r τ v_llbc).map fun q => dataTyLeafCount (giveBackDataTy [r] q.1)).sum =
          ((τ.projMutDataTysAt r).map dataTyLeafCount).sum →
        (llbcMutProjSlotsAt r τ v_llbc).map (fun q => giveBackDataTy [r] q.1) = τ.projMutDataTysAt r)
  | .pair τ₀ τ₁, v_llbc => by
    cases v_llbc with
    | pair v₀ v₁ =>
      have ⟨hl0, he0⟩ := llbcMutProjSlotsAt_leafCount_le r τ₀ v₀
      have ⟨hl1, he1⟩ := llbcMutProjSlotsAt_leafCount_le r τ₁ v₁
      simp only [llbcMutProjSlotsAt, Ty.projMutDataTysAt, List.map_append, List.sum_append]
      refine ⟨Nat.add_le_add hl0 hl1, fun heq => ?_⟩
      rw [he0 (by omega), he1 (by omega)]
    | _ =>
      simp only [llbcMutProjSlotsAt, List.map_nil, List.sum_nil]
      exact ⟨Nat.zero_le _, fun h0 => (list_map_leafCount_sum_pos id h0.symm).symm⟩
  | .sum τ₀ τ₁, v_llbc => by
    by_cases hbor : (.sum τ₀ τ₁ : Ty).hasBorrows = Bool.true
    · cases hg : giveBackDataTy? [r] (.sum τ₀ τ₁) with
      | none => simp [llbcMutProjSlotsAt, Ty.projMutDataTysAt, hg]
      | some d =>
        simp [llbcMutProjSlotsAt, Ty.projMutDataTysAt, giveBackDataTy, hbor, hg]
    · have hnb : (.sum τ₀ τ₁ : Ty).hasBorrows = Bool.false := Bool.eq_false_iff.mpr hbor
      have hg := giveBackDataTy?_eq_none_of_hasBorrows_false [r] hnb
      simp [llbcMutProjSlotsAt, Ty.projMutDataTysAt, hnb, hg]
  | .adt s, v_llbc => by
    dsimp only [llbcMutProjSlotsAt, Ty.projMutDataTysAt]
    by_cases hbor : s.hasBorrows = Bool.true
    · rw [hbor]
      cases hg : giveBackDataTy? [r] (.adt s) with
      | none => simp
      | some d => simp [giveBackDataTy, hg]
    · have hnb : s.hasBorrows = Bool.false := Bool.eq_false_iff.mpr hbor
      have hg := giveBackDataTy?_eq_none_of_hasBorrows_false [r] (τ := .adt s) hnb
      rw [hnb, hg]
      simp
  | .bool, _ | .int, _ | .unit, _ | .rawPtr _, _ | .unsafeCell _, _ | .ref _ _, _ | .refMut _ _, _ =>
    by simp [llbcMutProjSlotsAt, Ty.projMutDataTysAt]

private theorem llbcNestedParamMutSlotsAt_leafCount_le (r : RegionVar) :
    ∀ (τ : Ty) (v_llbc : LLBC.Val),
      ((llbcNestedParamMutSlotsAt r τ v_llbc).map fun q => dataTyLeafCount (giveBackDataTy [r] q.1)).sum ≤
        ((τ.nestedMutInnerDataTysAt r).map dataTyLeafCount).sum ∧
      (((llbcNestedParamMutSlotsAt r τ v_llbc).map fun q => dataTyLeafCount (giveBackDataTy [r] q.1)).sum =
          ((τ.nestedMutInnerDataTysAt r).map dataTyLeafCount).sum →
        (llbcNestedParamMutSlotsAt r τ v_llbc).map (fun q => giveBackDataTy [r] q.1) = τ.nestedMutInnerDataTysAt r)
  | .pair τ₀ τ₁, v_llbc => by
    cases v_llbc with
    | pair v₀ v₁ =>
      have ⟨hl0, he0⟩ := llbcNestedParamMutSlotsAt_leafCount_le r τ₀ v₀
      have ⟨hl1, he1⟩ := llbcNestedParamMutSlotsAt_leafCount_le r τ₁ v₁
      simp only [llbcNestedParamMutSlotsAt, Ty.nestedMutInnerDataTysAt, List.map_append, List.sum_append]
      refine ⟨Nat.add_le_add hl0 hl1, fun heq => ?_⟩
      rw [he0 (by omega), he1 (by omega)]
    | _ =>
      simp only [llbcNestedParamMutSlotsAt, List.map_nil, List.sum_nil]
      exact ⟨Nat.zero_le _, fun h0 => (list_map_leafCount_sum_pos id h0.symm).symm⟩
  | .refMut ρ' τ_in, v_llbc => by
    cases v_llbc with
    | borrowMut _ _ =>
      dsimp only [llbcNestedParamMutSlotsAt, Ty.nestedMutInnerDataTysAt]
      by_cases hc : (ρ' != r && τ_in.hasBorrows && τ_in.flatMut && τ_in.containsRegion r) = Bool.true
      · cases hg : giveBackDataTy? [r] τ_in with
        | none => simp [hc]
        | some d => simp [hc, giveBackDataTy, hg]
      · have hcf : (ρ' != r && τ_in.hasBorrows && τ_in.flatMut && τ_in.containsRegion r) = Bool.false :=
          Bool.eq_false_iff.mpr hc
        simp [hcf]
    | _ =>
      simp only [llbcNestedParamMutSlotsAt, List.map_nil, List.sum_nil]
      exact ⟨Nat.zero_le _, fun h0 => (list_map_leafCount_sum_pos id h0.symm).symm⟩
  | .bool, _ | .int, _ | .unit, _ | .rawPtr _, _ | .unsafeCell _, _ | .ref _ _, _ | .sum _ _, _ | .adt _, _ =>
    by simp [llbcNestedParamMutSlotsAt, Ty.nestedMutInnerDataTysAt]

private theorem llbcSlots_list_leafCount_le (r : RegionVar) :
    ∀ {ps : List (Var × Ty)} {llbcs : List LLBC.Val},
      ps.length = llbcs.length →
      (((ps.zip llbcs).flatMap fun q => llbcMutProjSlotsAt r q.1.2 q.2).map fun q =>
          dataTyLeafCount (giveBackDataTy [r] q.1)).sum +
        (((ps.zip llbcs).flatMap fun q => llbcNestedParamMutSlotsAt r q.1.2 q.2).map fun q =>
          dataTyLeafCount (giveBackDataTy [r] q.1)).sum ≤
        (((ps.map Prod.snd).flatMap fun τ => τ.projMutDataTysAt r).map dataTyLeafCount).sum +
        (((ps.map Prod.snd).flatMap (Ty.nestedMutInnerDataTysAt r)).map dataTyLeafCount).sum ∧
      ((((ps.zip llbcs).flatMap fun q => llbcMutProjSlotsAt r q.1.2 q.2).map fun q =>
          dataTyLeafCount (giveBackDataTy [r] q.1)).sum +
        (((ps.zip llbcs).flatMap fun q => llbcNestedParamMutSlotsAt r q.1.2 q.2).map fun q =>
          dataTyLeafCount (giveBackDataTy [r] q.1)).sum =
        (((ps.map Prod.snd).flatMap fun τ => τ.projMutDataTysAt r).map dataTyLeafCount).sum +
        (((ps.map Prod.snd).flatMap (Ty.nestedMutInnerDataTysAt r)).map dataTyLeafCount).sum →
        (((ps.zip llbcs).flatMap fun q => llbcMutProjSlotsAt r q.1.2 q.2).map fun q => giveBackDataTy [r] q.1) =
          (ps.map Prod.snd).flatMap (fun τ => τ.projMutDataTysAt r) ∧
        (((ps.zip llbcs).flatMap fun q => llbcNestedParamMutSlotsAt r q.1.2 q.2).map fun q => giveBackDataTy [r] q.1) =
          (ps.map Prod.snd).flatMap (Ty.nestedMutInnerDataTysAt r))
  | [], [], _ => by simp
  | _ :: _, [], h => by simp at h
  | [], _ :: _, h => by simp at h
  | (_, τ) :: ps, v_llbc :: llbcs, hlen => by
    have ⟨hpl, hpe⟩ := llbcMutProjSlotsAt_leafCount_le r τ v_llbc
    have ⟨hnl, hne⟩ := llbcNestedParamMutSlotsAt_leafCount_le r τ v_llbc
    have ⟨htl, hte⟩ := llbcSlots_list_leafCount_le r (ps := ps) (llbcs := llbcs) (by simp at hlen; exact hlen)
    simp only [List.zip_cons_cons, List.flatMap_cons, List.map_append, List.sum_append, List.map_cons]
    refine ⟨by omega, fun heq => ?_⟩
    have ⟨hp_eq, hn_eq⟩ := hte (by omega)
    rw [hpe (by omega), hne (by omega), hp_eq, hn_eq]
    exact ⟨rfl, rfl⟩

private theorem projInput_giveBack_none_slots_nil {Ω : State} {r : RegionVar} :
    ∀ {v : Val} {τ : Ty} {vals : List Val} {projs : List AbsProj},
      ProjInput Ω r v τ vals projs →
      giveBackDataTy? [r] τ = none →
      vals.flatMap activeBorrowMutTys = [] ∧
      projs.filterMap AbsProj.projBorrowsSlotData? = []
  | _, _, _, _, .ignore _, _ => ⟨rfl, rfl⟩
  | _, .pair τ₀ τ₁, _, _, .pair h₀ h₁, hg => by
    have ⟨hg0, hg1⟩ : giveBackDataTy? [r] τ₀ = none ∧ giveBackDataTy? [r] τ₁ = none := by
      dsimp only [giveBackDataTy?] at hg
      cases h0g : giveBackDataTy? [r] τ₀ <;> cases h1g : giveBackDataTy? [r] τ₁ <;>
        simp [combinePairBackTy, h0g, h1g] at hg
      exact ⟨rfl, rfl⟩
    have ⟨hv0, hp0⟩ := projInput_giveBack_none_slots_nil h₀ hg0
    have ⟨hv1, hp1⟩ := projInput_giveBack_none_slots_nil h₁ hg1
    simp [List.flatMap_append, List.filterMap_append, hv0, hv1, hp0, hp1]
  | _, .sum τ₀ τ₁, _, _, .sumLeft hinner _ hnm, _ => by
    have hg0 : giveBackDataTy? [r] τ₀ = none := by
      dsimp only [giveBackDataTy?] at hnm
      cases h0g : giveBackDataTy? [r] τ₀ <;> cases h1g : giveBackDataTy? [r] τ₁ <;>
        simp [h0g, h1g] at hnm
      rfl
    exact projInput_giveBack_none_slots_nil hinner hg0
  | _, .sum τ₀ τ₁, _, _, .sumRight hinner _ hnm, _ => by
    have hg1 : giveBackDataTy? [r] τ₁ = none := by
      dsimp only [giveBackDataTy?] at hnm
      cases h0g : giveBackDataTy? [r] τ₀ <;> cases h1g : giveBackDataTy? [r] τ₁ <;>
        simp [h0g, h1g] at hnm
      rfl
    exact projInput_giveBack_none_slots_nil hinner hg1
  | _, _, _, _, .shared _, _ => ⟨rfl, rfl⟩
  | _, _, _, _, .sharedOpaque _ _ _ _ _, _ => by
    split <;> exact ⟨rfl, rfl⟩
  | _, _, _, _, .sharedNested _ hunf _ _ hinner, _ => by
    have ⟨hvi, _, hpi⟩ := projInput_hasMutBorrows_false_no_mut hinner (Ty.canUnfoldShared_hasMutBorrows_false hunf)
    refine ⟨by rw [List.flatMap_append, hvi]; split <;> rfl, hpi⟩
  | _, _, _, _, .mut _, hg => by simp [giveBackDataTy?] at hg
  | _, _, _, _, .symProj _ _ _ _ _, hg => by
    simp [AbsProj.projBorrowsSlotData?, hg]

private theorem giveBackDataTy?_singleton_eq_none_of_containsRegion_false_mk {r : RegionVar}
    {τ : Ty} (h : τ.containsRegion r = Bool.false) : giveBackDataTy? [r] τ = none :=
  giveBackDataTy?_eq_none_of_containsAnyRegion_false (R := [r]) (by simp [Ty.containsAnyRegion, h])

private theorem ty_containsRegion_false_mutTys {r : RegionVar} :
    ∀ {τ : Ty}, τ.containsRegion r = Bool.false →
      τ.directMutDataTysAt r = [] ∧ τ.projMutDataTysAt r = [] ∧ τ.nestedMutInnerDataTysAt r = []
  | .bool, _ | .int, _ | .unit, _ | .rawPtr _, _ | .unsafeCell _, _ | .ref _ _, _ =>
    ⟨rfl, rfl, rfl⟩
  | .pair τ₀ τ₁, hc => by
    simp only [Ty.containsRegion, Bool.or_eq_false_iff] at hc
    have ⟨hd0, hp0, hn0⟩ := ty_containsRegion_false_mutTys hc.1
    have ⟨hd1, hp1, hn1⟩ := ty_containsRegion_false_mutTys hc.2
    simp [Ty.directMutDataTysAt, Ty.projMutDataTysAt, Ty.nestedMutInnerDataTysAt, hd0, hp0, hn0, hd1, hp1, hn1]
  | .sum τ₀ τ₁, hc => by
    have hg := giveBackDataTy?_singleton_eq_none_of_containsRegion_false_mk hc
    simp [Ty.directMutDataTysAt, Ty.projMutDataTysAt, Ty.nestedMutInnerDataTysAt, hg]
  | .adt s, hc => by
    have hg := giveBackDataTy?_singleton_eq_none_of_containsRegion_false_mk hc
    simp [Ty.directMutDataTysAt, Ty.projMutDataTysAt, Ty.nestedMutInnerDataTysAt, hg]
  | .refMut ρ τ_in, hc => by
    simp only [Ty.containsRegion, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hc
    have hne : (ρ == r) = Bool.false := beq_eq_false_iff_ne.mpr hc.1.symm
    simp [Ty.directMutDataTysAt, Ty.projMutDataTysAt, Ty.nestedMutInnerDataTysAt, hne, hc.2]

private theorem ty_hasBorrows_false_mutTys {r : RegionVar} :
    ∀ {τ : Ty}, τ.hasBorrows = Bool.false →
      τ.directMutDataTysAt r = [] ∧ τ.projMutDataTysAt r = [] ∧ τ.nestedMutInnerDataTysAt r = []
  | .bool, _ | .int, _ | .unit, _ | .rawPtr _, _ | .unsafeCell _, _ | .ref _ _, _ =>
    ⟨rfl, rfl, rfl⟩
  | .pair τ₀ τ₁, hb => by
    simp only [Ty.hasBorrows, Bool.or_eq_false_iff] at hb
    have ⟨hd0, hp0, hn0⟩ := ty_hasBorrows_false_mutTys (r := r) hb.1
    have ⟨hd1, hp1, hn1⟩ := ty_hasBorrows_false_mutTys (r := r) hb.2
    simp [Ty.directMutDataTysAt, Ty.projMutDataTysAt, Ty.nestedMutInnerDataTysAt, hd0, hp0, hn0, hd1, hp1, hn1]
  | .sum τ₀ τ₁, hb => by
    have hg := giveBackDataTy?_eq_none_of_hasBorrows_false [r] hb
    simp [Ty.directMutDataTysAt, Ty.projMutDataTysAt, Ty.nestedMutInnerDataTysAt, hg]
  | .adt s, hb => by
    have hg := giveBackDataTy?_eq_none_of_hasBorrows_false [r] hb
    simp [Ty.directMutDataTysAt, Ty.projMutDataTysAt, Ty.nestedMutInnerDataTysAt, hg]
  | .refMut _ _, hb => by simp [Ty.hasBorrows] at hb

private theorem projInputNested_slots_nil_of_hasBorrows_false {Ω : State} {r : RegionVar} :
    ∀ {isInner : Bool} {v : Val} {τ : Ty} {dir nest : List Val} {projs pipe : List AbsProj},
      ProjInputNested Ω r isInner v τ dir nest projs pipe →
      τ.hasBorrows = Bool.false →
      dir.flatMap activeBorrowMutTys = [] ∧
      nest.flatMap activeBorrowMutTys = [] ∧
      projs.filterMap AbsProj.projBorrowsSlotData? = []
  | _, _, _, _, _, _, _, .base h, hb => by
    have hg := giveBackDataTy?_eq_none_of_hasBorrows_false [r] hb
    have ⟨hd, hp⟩ := projInput_giveBack_none_slots_nil h hg
    exact ⟨hd, rfl, hp⟩
  | _, _, _, _, _, _, _, .pair h₀ h₁, hb => by
    simp only [Ty.hasBorrows, Bool.or_eq_false_iff] at hb
    have ⟨hd0, hn0, hp0⟩ := projInputNested_slots_nil_of_hasBorrows_false h₀ hb.1
    have ⟨hd1, hn1, hp1⟩ := projInputNested_slots_nil_of_hasBorrows_false h₁ hb.2
    simp [List.flatMap_append, List.filterMap_append, hd0, hn0, hp0, hd1, hn1, hp1]
  | _, _, _, _, _, _, _, .sumLeft hinner _ _, hb => by
    simp only [Ty.hasBorrows, Bool.or_eq_false_iff] at hb
    exact projInputNested_slots_nil_of_hasBorrows_false hinner hb.1
  | _, _, _, _, _, _, _, .sumRight hinner _ _, hb => by
    simp only [Ty.hasBorrows, Bool.or_eq_false_iff] at hb
    exact projInputNested_slots_nil_of_hasBorrows_false hinner hb.2
  | _, _, _, _, _, _, _, .mutNested _ _ _ _, hb => by
    simp [Ty.hasBorrows] at hb
  | _, _, _, _, _, _, _, .symProjInner _ _ _ _, hb => by
    have hg := giveBackDataTy?_eq_none_of_hasBorrows_false [r] hb
    simp [AbsProj.projBorrowsSlotData?, hg]

private theorem projInput_flatMut_leafCount {Ω : State} {regions : List RegionVar} {r : RegionVar} :
    ∀ {v : Val} {τ : Ty} {vals : List Val} {projs : List AbsProj},
      WellTypedArgNested Ω regions Bool.true v τ →
      τ.flatMut = Bool.true →
      ProjInput Ω r v τ vals projs →
      ((vals.flatMap activeBorrowMutTys).map fun p => dataTyLeafCount (eraseTyData p.2)).sum +
        ((projs.filterMap AbsProj.projBorrowsSlotData?).map fun q => dataTyLeafCount q.2).sum =
        ((giveBackDataTy? [r] τ).toList.map dataTyLeafCount).sum
  | _, _, _, _, _, _, .ignore hnoReg => by
    have hg := giveBackDataTy?_singleton_eq_none_of_containsRegion_false_mk hnoReg
    simp [hg]
  | _, .pair τ₀ τ₁, _, _, hwt, hflat, .pair h₀ h₁ => by
    simp only [Ty.flatMut, Bool.and_eq_true] at hflat
    cases hwt with
    | base hb =>
      cases hb with
      | symbolic hnb _ _ _ =>
        have hg := giveBackDataTy?_eq_none_of_hasBorrows_false [r] hnb
        have ⟨hv, hp⟩ := projInput_giveBack_none_slots_nil (.pair h₀ h₁) hg
        simp [hv, hp, hg]
      | pair ha hb =>
        have ih0 := projInput_flatMut_leafCount (.base ha) hflat.1 h₀
        have ih1 := projInput_flatMut_leafCount (.base hb) hflat.2 h₁
        simp only [List.flatMap_append, List.filterMap_append, List.map_append, List.sum_append,
          giveBackDataTy?]
        cases hg0 : giveBackDataTy? [r] τ₀ <;> cases hg1 : giveBackDataTy? [r] τ₁ <;>
          simp [combinePairBackTy, hg0, hg1, dataTyLeafCount] at ih0 ih1 ⊢ <;> omega
    | pair ha hb =>
      have ih0 := projInput_flatMut_leafCount ha hflat.1 h₀
      have ih1 := projInput_flatMut_leafCount hb hflat.2 h₁
      simp only [List.flatMap_append, List.filterMap_append, List.map_append, List.sum_append,
        giveBackDataTy?]
      cases hg0 : giveBackDataTy? [r] τ₀ <;> cases hg1 : giveBackDataTy? [r] τ₁ <;>
        simp [combinePairBackTy, hg0, hg1, dataTyLeafCount] at ih0 ih1 ⊢ <;> omega
  | _, .sum τ₀ τ₁, _, _, _, _, .sumLeft hinner _ hnm => by
    have hg0 : giveBackDataTy? [r] τ₀ = none := by
      dsimp only [giveBackDataTy?] at hnm
      cases h0g : giveBackDataTy? [r] τ₀ <;> cases h1g : giveBackDataTy? [r] τ₁ <;>
        simp [h0g, h1g] at hnm
      rfl
    have ⟨hv, hp⟩ := projInput_giveBack_none_slots_nil hinner hg0
    simp [hv, hp, hnm]
  | _, .sum τ₀ τ₁, _, _, _, _, .sumRight hinner _ hnm => by
    have hg1 : giveBackDataTy? [r] τ₁ = none := by
      dsimp only [giveBackDataTy?] at hnm
      cases h0g : giveBackDataTy? [r] τ₀ <;> cases h1g : giveBackDataTy? [r] τ₁ <;>
        simp [h0g, h1g] at hnm
      rfl
    have ⟨hv, hp⟩ := projInput_giveBack_none_slots_nil hinner hg1
    simp [hv, hp, hnm]
  | _, _, _, _, _, _, .shared _ => by simp [giveBackDataTy?, activeBorrowMutTys]
  | _, _, _, _, _, _, .sharedOpaque _ _ _ _ _ => by
    split <;> simp [giveBackDataTy?, activeBorrowMutTys]
  | _, _, _, _, _, _, .sharedNested _ hunf _ _ hinner => by
    have ⟨hvi, _, hpi⟩ := projInput_hasMutBorrows_false_no_mut hinner (Ty.canUnfoldShared_hasMutBorrows_false hunf)
    rw [List.flatMap_append, hvi, hpi]
    split <;> simp [giveBackDataTy?, activeBorrowMutTys]
  | _, _, _, _, _, _, .mut _ => by
    simp [giveBackDataTy?, activeBorrowMutTys, Val.ty]
  | _, _, _, _, _, _, .symProj _ _ _ _ _ => by
    simp only [List.flatMap_nil, List.map_nil, List.sum_nil, Nat.zero_add,
      List.filterMap_cons, AbsProj.projBorrowsSlotData?, List.filterMap_nil]
    cases hg : giveBackDataTy? [r] _ <;> simp

private theorem projInputNested_flatMut_leafCount {Ω : State} {regions : List RegionVar} {r : RegionVar} :
    ∀ {v : Val} {τ : Ty} {dir nest : List Val} {projs pipe : List AbsProj},
      WellTypedArgNested Ω regions Bool.true v τ →
      τ.flatMut = Bool.true →
      ProjInputNested Ω r Bool.true v τ dir nest projs pipe →
      (((dir ++ nest).flatMap activeBorrowMutTys).map fun p => dataTyLeafCount (eraseTyData p.2)).sum +
        ((projs.filterMap AbsProj.projBorrowsSlotData?).map fun q => dataTyLeafCount q.2).sum =
        ((giveBackDataTy? [r] τ).toList.map dataTyLeafCount).sum
  | _, _, _, _, _, _, hwt, hflat, .base h => by
    rw [List.append_nil]
    exact projInput_flatMut_leafCount hwt hflat h
  | _, .pair τ₀ τ₁, _, _, _, _, hwt, hflat, .pair h₀ h₁ => by
    simp only [Ty.flatMut, Bool.and_eq_true] at hflat
    cases hwt with
    | base hb =>
      cases hb with
      | symbolic hnb _ _ _ =>
        have hg := giveBackDataTy?_eq_none_of_hasBorrows_false [r] hnb
        have ⟨hd, hn, hp⟩ := projInputNested_slots_nil_of_hasBorrows_false (.pair h₀ h₁) hnb
        rw [List.flatMap_append, hd, hn]
        simp [hp, hg]
      | pair ha hb =>
        have ih0 := projInputNested_flatMut_leafCount (.base ha) hflat.1 h₀
        have ih1 := projInputNested_flatMut_leafCount (.base hb) hflat.2 h₁
        simp only [List.flatMap_append, List.filterMap_append, List.map_append, List.sum_append,
          giveBackDataTy?] at ih0 ih1 ⊢
        cases hg0 : giveBackDataTy? [r] τ₀ <;> cases hg1 : giveBackDataTy? [r] τ₁ <;>
          simp [combinePairBackTy, hg0, hg1, dataTyLeafCount] at ih0 ih1 ⊢ <;> omega
    | pair ha hb =>
      have ih0 := projInputNested_flatMut_leafCount ha hflat.1 h₀
      have ih1 := projInputNested_flatMut_leafCount hb hflat.2 h₁
      simp only [List.flatMap_append, List.filterMap_append, List.map_append, List.sum_append,
        giveBackDataTy?] at ih0 ih1 ⊢
      cases hg0 : giveBackDataTy? [r] τ₀ <;> cases hg1 : giveBackDataTy? [r] τ₁ <;>
        simp [combinePairBackTy, hg0, hg1, dataTyLeafCount] at ih0 ih1 ⊢ <;> omega
  | _, .sum τ₀ τ₁, _, _, _, _, hwt, hflat, .sumLeft hinner heq hnm => by
    simp only [Ty.flatMut, Bool.and_eq_true] at hflat
    have hg0 : giveBackDataTy? [r] τ₀ = none := by
      dsimp only [giveBackDataTy?] at hnm
      cases h0g : giveBackDataTy? [r] τ₀ <;> cases h1g : giveBackDataTy? [r] τ₁ <;>
        simp [h0g, h1g] at hnm
      rfl
    cases hwt with
    | base hb =>
      cases hb with
      | symbolic hnb _ _ _ =>
        have ⟨hd, hn, hp⟩ := projInputNested_slots_nil_of_hasBorrows_false (.sumLeft hinner heq hnm) hnb
        simp [List.flatMap_append, hd, hn, hp, hnm]
      | sumLeft ha _ =>
        have ih0 := projInputNested_flatMut_leafCount (.base ha) hflat.1 hinner
        rw [hg0] at ih0
        simp only [Option.toList_none, List.map_nil, List.sum_nil] at ih0
        simp only [hnm, Option.toList_none, List.map_nil, List.sum_nil]
        exact ih0
    | sumLeft ha _ =>
      have ih0 := projInputNested_flatMut_leafCount ha hflat.1 hinner
      rw [hg0] at ih0
      simp only [Option.toList_none, List.map_nil, List.sum_nil] at ih0
      simp only [hnm, Option.toList_none, List.map_nil, List.sum_nil]
      exact ih0
  | _, .sum τ₀ τ₁, _, _, _, _, hwt, hflat, .sumRight hinner heq hnm => by
    simp only [Ty.flatMut, Bool.and_eq_true] at hflat
    have hg1 : giveBackDataTy? [r] τ₁ = none := by
      dsimp only [giveBackDataTy?] at hnm
      cases h0g : giveBackDataTy? [r] τ₀ <;> cases h1g : giveBackDataTy? [r] τ₁ <;>
        simp [h0g, h1g] at hnm
      rfl
    cases hwt with
    | base hb =>
      cases hb with
      | symbolic hnb _ _ _ =>
        have ⟨hd, hn, hp⟩ := projInputNested_slots_nil_of_hasBorrows_false (.sumRight hinner heq hnm) hnb
        simp [List.flatMap_append, hd, hn, hp, hnm]
      | sumRight ha _ =>
        have ih1 := projInputNested_flatMut_leafCount (.base ha) hflat.2 hinner
        rw [hg1] at ih1
        simp only [Option.toList_none, List.map_nil, List.sum_nil] at ih1
        simp only [hnm, Option.toList_none, List.map_nil, List.sum_nil]
        exact ih1
    | sumRight ha _ =>
      have ih1 := projInputNested_flatMut_leafCount ha hflat.2 hinner
      rw [hg1] at ih1
      simp only [Option.toList_none, List.map_nil, List.sum_nil] at ih1
      simp only [hnm, Option.toList_none, List.map_nil, List.sum_nil]
      exact ih1
  | _, _, _, _, _, _, _, hflat, .mutNested hbor _ _ _ => by
    simp [Ty.flatMut, hbor] at hflat
  | _, τ, _, _, _, _, _, _, .symProjInner _ _ _ _ => by
    simp only [List.append_nil, List.flatMap_nil, List.map_nil, List.sum_nil, Nat.zero_add,
      List.filterMap_cons, AbsProj.projBorrowsSlotData?, List.filterMap_nil]
    cases hg : giveBackDataTy? [r] τ <;> simp

private theorem wellTypedArgNested_projInput_mutSlots {Ω : State} {regions : List RegionVar} {r : RegionVar} :
    ∀ {v : Val} {τ : Ty} {vals : List Val} {projs : List AbsProj},
      WellTypedArgNested Ω regions Bool.false v τ →
      ProjInput Ω r v τ vals projs →
      (vals.flatMap activeBorrowMutTys).map (fun sl => eraseTyData sl.2) = τ.directMutDataTysAt r ∧
      ((projs.filterMap AbsProj.projBorrowsSlotData?).map fun q => dataTyLeafCount q.2).sum =
        ((τ.projMutDataTysAt r).map dataTyLeafCount).sum +
        ((τ.nestedMutInnerDataTysAt r).map dataTyLeafCount).sum
  | _, _, _, _, _, .ignore hnoReg => by
    have ⟨hd, hp, hn⟩ := ty_containsRegion_false_mutTys hnoReg
    simp [hd, hp, hn]
  | _, .pair τ₀ τ₁, _, _, hwt, .pair h₀ h₁ => by
    cases hwt with
    | base hb =>
      cases hb with
      | symbolic hnb _ _ _ =>
        have hg := giveBackDataTy?_eq_none_of_hasBorrows_false [r] hnb
        have ⟨hv, hp⟩ := projInput_giveBack_none_slots_nil (.pair h₀ h₁) hg
        have ⟨hd, hpr, hn⟩ := ty_hasBorrows_false_mutTys (r := r) hnb
        simp [hv, hp, hd, hpr, hn]
      | pair ha hb =>
        have ⟨hd0, hs0⟩ := wellTypedArgNested_projInput_mutSlots (.base ha) h₀
        have ⟨hd1, hs1⟩ := wellTypedArgNested_projInput_mutSlots (.base hb) h₁
        simp only [List.flatMap_append, List.filterMap_append, List.map_append, List.sum_append,
          Ty.directMutDataTysAt, Ty.projMutDataTysAt, Ty.nestedMutInnerDataTysAt]
        rw [hd0, hd1]
        exact ⟨rfl, by omega⟩
    | pair ha hb =>
      have ⟨hd0, hs0⟩ := wellTypedArgNested_projInput_mutSlots ha h₀
      have ⟨hd1, hs1⟩ := wellTypedArgNested_projInput_mutSlots hb h₁
      simp only [List.flatMap_append, List.filterMap_append, List.map_append, List.sum_append,
        Ty.directMutDataTysAt, Ty.projMutDataTysAt, Ty.nestedMutInnerDataTysAt]
      rw [hd0, hd1]
      exact ⟨rfl, by omega⟩
  | _, .sum τ₀ τ₁, _, _, _, .sumLeft hinner _ hnm => by
    have hg0 : giveBackDataTy? [r] τ₀ = none := by
      dsimp only [giveBackDataTy?] at hnm
      cases h0g : giveBackDataTy? [r] τ₀ <;> cases h1g : giveBackDataTy? [r] τ₁ <;>
        simp [h0g, h1g] at hnm
      rfl
    have ⟨hv, hp⟩ := projInput_giveBack_none_slots_nil hinner hg0
    simp [hv, hp, Ty.directMutDataTysAt, Ty.projMutDataTysAt, Ty.nestedMutInnerDataTysAt, hnm]
  | _, .sum τ₀ τ₁, _, _, _, .sumRight hinner _ hnm => by
    have hg1 : giveBackDataTy? [r] τ₁ = none := by
      dsimp only [giveBackDataTy?] at hnm
      cases h0g : giveBackDataTy? [r] τ₀ <;> cases h1g : giveBackDataTy? [r] τ₁ <;>
        simp [h0g, h1g] at hnm
      rfl
    have ⟨hv, hp⟩ := projInput_giveBack_none_slots_nil hinner hg1
    simp [hv, hp, Ty.directMutDataTysAt, Ty.projMutDataTysAt, Ty.nestedMutInnerDataTysAt, hnm]
  | _, _, _, _, _, .shared _ => by
    simp [activeBorrowMutTys, Ty.directMutDataTysAt, Ty.projMutDataTysAt, Ty.nestedMutInnerDataTysAt]
  | _, _, _, _, _, .sharedOpaque _ _ _ _ _ => by
    split <;> simp [activeBorrowMutTys, Ty.directMutDataTysAt, Ty.projMutDataTysAt, Ty.nestedMutInnerDataTysAt]
  | _, _, _, _, _, .sharedNested _ hunf _ _ hinner => by
    have ⟨hvi, _, hpi⟩ := projInput_hasMutBorrows_false_no_mut hinner (Ty.canUnfoldShared_hasMutBorrows_false hunf)
    rw [List.flatMap_append, hvi, hpi]
    split <;> simp [activeBorrowMutTys, Ty.directMutDataTysAt, Ty.projMutDataTysAt, Ty.nestedMutInnerDataTysAt]
  | _, _, _, _, _, .mut _ => by
    simp [activeBorrowMutTys, Val.ty, Ty.directMutDataTysAt, Ty.projMutDataTysAt,
      Ty.nestedMutInnerDataTysAt]
  | _, τ, _, _, hwt, .symProj _ _ _ _ _ => by
    have hhead : τ.isSymProjHead = Bool.true := by
      cases hwt with
      | base hb =>
        cases hb with
        | symbolic _ hpl _ _ => simp [Val.isPlainVal] at hpl
        | symProj _ _ _ _ hh => exact hh
    cases τ <;> simp [Ty.isSymProjHead] at hhead <;>
      dsimp only [List.filterMap, AbsProj.projBorrowsSlotData?] <;>
      cases hg : giveBackDataTy? [r] _ <;>
      simp [Ty.directMutDataTysAt, Ty.projMutDataTysAt, Ty.nestedMutInnerDataTysAt, hg]

private theorem projInputNested_slots_nil_of_hasMutBorrows_false {Ω : State} {r : RegionVar} :
    ∀ {v : Val} {τ : Ty} {dir nest : List Val} {projs pipe : List AbsProj},
      ProjInputNested Ω r Bool.false v τ dir nest projs pipe →
      τ.hasMutBorrows = Bool.false →
      dir.flatMap activeBorrowMutTys = [] ∧
      nest.flatMap activeBorrowMutTys = [] ∧
      projs.filterMap AbsProj.projBorrowsSlotData? = []
  | _, _, _, _, _, _, .base h, hm => by
    have hg := giveBackDataTy?_singleton_eq_none_of_hasMutBorrows_false r hm
    have ⟨hd, hp⟩ := projInput_giveBack_none_slots_nil h hg
    exact ⟨hd, rfl, hp⟩
  | _, _, _, _, _, _, .pair h₀ h₁, hm => by
    simp only [Ty.hasMutBorrows, Bool.or_eq_false_iff] at hm
    have ⟨hd0, hn0, hp0⟩ := projInputNested_slots_nil_of_hasMutBorrows_false h₀ hm.1
    have ⟨hd1, hn1, hp1⟩ := projInputNested_slots_nil_of_hasMutBorrows_false h₁ hm.2
    simp [List.flatMap_append, List.filterMap_append, hd0, hn0, hp0, hd1, hn1, hp1]
  | _, _, _, _, _, _, .sumLeft hinner _ _, hm => by
    simp only [Ty.hasMutBorrows, Bool.or_eq_false_iff] at hm
    exact projInputNested_slots_nil_of_hasMutBorrows_false hinner hm.1
  | _, _, _, _, _, _, .sumRight hinner _ _, hm => by
    simp only [Ty.hasMutBorrows, Bool.or_eq_false_iff] at hm
    exact projInputNested_slots_nil_of_hasMutBorrows_false hinner hm.2
  | _, _, _, _, _, _, .mutNested _ _ _ _, hm => by
    simp [Ty.hasMutBorrows] at hm

private theorem wellTypedArgNested_projInputNested_mutSlots {Ω : State} {regions : List RegionVar} {r : RegionVar} :
    ∀ {v : Val} {τ : Ty} {dir nest : List Val} {projs pipe : List AbsProj},
      WellTypedArgNested Ω regions Bool.false v τ →
      τ.noNestedMutInSum = Bool.true →
      ProjInputNested Ω r Bool.false v τ dir nest projs pipe →
      (dir.flatMap activeBorrowMutTys).map (fun sl => eraseTyData sl.2) = τ.directMutDataTysAt r ∧
      ((nest.flatMap activeBorrowMutTys).map fun p => dataTyLeafCount (eraseTyData p.2)).sum +
        ((projs.filterMap AbsProj.projBorrowsSlotData?).map fun q => dataTyLeafCount q.2).sum =
        ((τ.projMutDataTysAt r).map dataTyLeafCount).sum +
        ((τ.nestedMutInnerDataTysAt r).map dataTyLeafCount).sum
  | _, _, _, _, _, _, hwt, _, .base h => by
    have ⟨hd, hs⟩ := wellTypedArgNested_projInput_mutSlots hwt h
    exact ⟨hd, by simpa using hs⟩
  | _, .pair τ₀ τ₁, _, _, _, _, hwt, hnsum, .pair h₀ h₁ => by
    simp only [Ty.noNestedMutInSum, Bool.and_eq_true] at hnsum
    cases hwt with
    | base hb =>
      cases hb with
      | symbolic hnb _ _ _ =>
        have ⟨hd, hn, hp⟩ := projInputNested_slots_nil_of_hasBorrows_false (.pair h₀ h₁) hnb
        have ⟨hdm, hpm, hnm⟩ := ty_hasBorrows_false_mutTys (r := r) hnb
        rw [hd, hn, hp]
        simp [hdm, hpm, hnm]
      | pair ha hb =>
        have ⟨hd0, hs0⟩ := wellTypedArgNested_projInputNested_mutSlots (.base ha) hnsum.1 h₀
        have ⟨hd1, hs1⟩ := wellTypedArgNested_projInputNested_mutSlots (.base hb) hnsum.2 h₁
        simp only [List.flatMap_append, List.filterMap_append, List.map_append, List.sum_append,
          Ty.directMutDataTysAt, Ty.projMutDataTysAt, Ty.nestedMutInnerDataTysAt]
        rw [hd0, hd1]
        exact ⟨rfl, by omega⟩
    | pair ha hb =>
      have ⟨hd0, hs0⟩ := wellTypedArgNested_projInputNested_mutSlots ha hnsum.1 h₀
      have ⟨hd1, hs1⟩ := wellTypedArgNested_projInputNested_mutSlots hb hnsum.2 h₁
      simp only [List.flatMap_append, List.filterMap_append, List.map_append, List.sum_append,
        Ty.directMutDataTysAt, Ty.projMutDataTysAt, Ty.nestedMutInnerDataTysAt]
      rw [hd0, hd1]
      exact ⟨rfl, by omega⟩
  | _, .sum τ₀ τ₁, _, _, _, _, _, hnsum, .sumLeft hinner _ hnm => by
    simp only [Ty.noNestedMutInSum, Bool.and_eq_true, Bool.not_eq_true'] at hnsum
    have ⟨hd, hn, hp⟩ := projInputNested_slots_nil_of_hasMutBorrows_false hinner hnsum.1.2
    simp [hd, hn, hp, Ty.directMutDataTysAt, Ty.projMutDataTysAt, Ty.nestedMutInnerDataTysAt, hnm]
  | _, .sum τ₀ τ₁, _, _, _, _, _, hnsum, .sumRight hinner _ hnm => by
    simp only [Ty.noNestedMutInSum, Bool.and_eq_true, Bool.not_eq_true'] at hnsum
    have ⟨hd, hn, hp⟩ := projInputNested_slots_nil_of_hasMutBorrows_false hinner hnsum.2
    simp [hd, hn, hp, Ty.directMutDataTysAt, Ty.projMutDataTysAt, Ty.nestedMutInnerDataTysAt, hnm]
  | .borrowMut _ v_in, .refMut ρ' τ_in, _, _, _, _, hwt, _, .mutNested hbor hflat hcon hinner => by
    have hwt_in : WellTypedArgNested Ω regions Bool.true v_in τ_in := by
      cases hwt with
      | base hb =>
        cases hb with
        | symbolic _ hpl _ _ => simp [Val.isPlainVal] at hpl
        | «mut» _ hnb _ _ _ => simp [hnb] at hbor
        | staticMut hnb _ _ _ _ _ _ _ => simp [hnb] at hbor
      | mutNested _ _ _ _ hi => exact hi
    by_cases hrr : r == ρ'
    · simp [(beq_iff_eq.mp hrr).symm, Ty.directMutDataTysAt, Ty.projMutDataTysAt,
        Ty.nestedMutInnerDataTysAt, activeBorrowMutTys, Val.ty]
    · have hrr_f : (r == ρ') = Bool.false := Bool.eq_false_iff.mpr hrr
      have hne : (ρ' != r) = Bool.true := by
        simp only [bne_iff_ne, ne_eq]; exact fun h => hrr (beq_iff_eq.mpr h.symm)
      have hne2 : (ρ' == r) = Bool.false := by
        simp only [beq_eq_false_iff_ne, ne_eq]; exact fun h => hrr (beq_iff_eq.mpr h.symm)
      simp only [hrr_f, Bool.false_eq_true, ↓reduceIte, List.flatMap_nil, List.map_nil,
        Ty.directMutDataTysAt, hne2, Ty.projMutDataTysAt, Ty.nestedMutInnerDataTysAt, hne, hbor, hflat,
        Bool.true_and, List.sum_nil, Nat.zero_add]
      have hleaf := projInputNested_flatMut_leafCount hwt_in hflat hinner
      refine ⟨trivial, ?_⟩
      by_cases hc : τ_in.containsRegion r = Bool.true
      · simpa [hc] using hleaf
      · have hcf : τ_in.containsRegion r = Bool.false := Bool.eq_false_iff.mpr hc
        have hg := giveBackDataTy?_singleton_eq_none_of_containsRegion_false_mk hcf
        rw [hg] at hleaf
        simpa [hcf] using hleaf

private theorem wellTypedArgsNested_projInputsNested_mutSlots {Ω : State} {regions : List RegionVar} {r : RegionVar} :
    ∀ {vs : List Val} {τs : List Ty} {dir nest : List Val} {projs pipe : List AbsProj},
      WellTypedArgsNested Ω regions vs τs →
      τs.all Ty.noNestedMutInSum = Bool.true →
      ProjInputsNested Ω r vs τs dir nest projs pipe →
      (dir.flatMap activeBorrowMutTys).map (fun sl => eraseTyData sl.2) = τs.flatMap (fun τ => τ.directMutDataTysAt r) ∧
      ((nest.flatMap activeBorrowMutTys).map fun p => dataTyLeafCount (eraseTyData p.2)).sum +
        ((projs.filterMap AbsProj.projBorrowsSlotData?).map fun q => dataTyLeafCount q.2).sum =
        ((τs.flatMap fun τ => τ.projMutDataTysAt r).map dataTyLeafCount).sum +
        ((τs.flatMap (Ty.nestedMutInnerDataTysAt r)).map dataTyLeafCount).sum
  | _, _, _, _, _, _, .nil, _, .nil => by simp
  | _, _, _, _, _, _, .cons hwh hwt, hnsum, .cons hph hpt => by
    simp only [List.all_cons, Bool.and_eq_true] at hnsum
    have ⟨hdh, hsh⟩ := wellTypedArgNested_projInputNested_mutSlots hwh hnsum.1 hph
    have ⟨hdt, hst⟩ := wellTypedArgsNested_projInputsNested_mutSlots hwt hnsum.2 hpt
    simp only [List.flatMap_cons, List.flatMap_append, List.filterMap_append, List.map_append, List.sum_append]
    rw [hdh, hdt]
    exact ⟨rfl, by omega⟩

private theorem list_forall2_eraseTyData_eq_mk {L : Loan → LLBC.Loan} :
    ∀ {kps : List (LLBC.Loan × Ty)} {sls : List (Loan × Ty)},
      List.Forall₂ (fun kp sl => kp.1 = L sl.1 ∧ kp.2 = sl.2) kps sls →
      kps.map (fun kp => eraseTyData kp.2) = sls.map (fun sl => eraseTyData sl.2)
  | _, _, .nil => rfl
  | _, _, .cons h ht => by
    simp only [List.map_cons, h.2]
    exact congrArg _ (list_forall2_eraseTyData_eq_mk ht)

private theorem mainOutDataTysAt_eq_of_h_arg_slots {Ω : State} {regions : List RegionVar} {L : Loan → LLBC.Loan}
    {fd : FunDecl} {argVals : List Val} {arg_llbcs : List LLBC.Val}
    {r : RegionVar} {ps_dir ps_nest : List Val} {projs_in pipe_in : List AbsProj}
    (hlen : fd.params.length = arg_llbcs.length)
    (hwt : WellTypedArgsNested Ω regions argVals (fd.params.map Prod.snd))
    (hnsum : (fd.params.map Prod.snd).all Ty.noNestedMutInSum = Bool.true)
    (hpin : ProjInputsNested Ω r argVals (fd.params.map Prod.snd) ps_dir ps_nest projs_in pipe_in)
    (hbor : List.Forall₂ (fun kp sl => kp.1 = L sl.1 ∧ kp.2 = sl.2)
      (llbcBorrowsOutListAtNested r fd.params arg_llbcs) (ps_dir.flatMap activeBorrowMutTys))
    (hsplit : ((fd.params.zip arg_llbcs).flatMap fun q => llbcNestedParamMutSlotsAt r q.1.2 q.2) =
      ((fd.params.zip (argVals.zip arg_llbcs)).flatMap fun q => llbcNestedParamMutSlotsConcrete r q.1.2 q.2.1 q.2.2) ++
      ((fd.params.zip (argVals.zip arg_llbcs)).flatMap fun q => llbcNestedParamMutSlotsSym r q.1.2 q.2.1 q.2.2))
    (hfm_conc : TyFlattenTargetMatchList r
      (((fd.params.zip (argVals.zip arg_llbcs)).flatMap fun q => llbcNestedParamMutSlotsConcrete r q.1.2 q.2.1 q.2.2).map Prod.fst)
      ((ps_nest.flatMap activeBorrowMutTys).map fun p => eraseTyData p.2))
    (hfm_sym : TyFlattenTargetMatchList r
      ((((fd.params.zip arg_llbcs).flatMap fun q => llbcMutProjSlotsAt r q.1.2 q.2) ++
        ((fd.params.zip (argVals.zip arg_llbcs)).flatMap fun q => llbcNestedParamMutSlotsSym r q.1.2 q.2.1 q.2.2)).map Prod.fst)
      ((projs_in.filterMap AbsProj.projBorrowsSlotData?).map Prod.snd)) :
    fd.mainOutDataTysAt r =
      (llbcBorrowsOutListAtNested r fd.params arg_llbcs).map (fun kp => eraseTyData kp.2) ++
      (((fd.params.zip arg_llbcs).flatMap fun q => llbcMutProjSlotsAt r q.1.2 q.2) ++
        ((fd.params.zip arg_llbcs).flatMap fun q => llbcNestedParamMutSlotsAt r q.1.2 q.2)).map
        (fun q => giveBackDataTy [r] q.1) := by
  have ⟨hdir_eq, hleaf_rhs⟩ := wellTypedArgsNested_projInputsNested_mutSlots hwt hnsum hpin
  have hbor_eq : (llbcBorrowsOutListAtNested r fd.params arg_llbcs).map (fun kp => eraseTyData kp.2) =
      (fd.params.map Prod.snd).flatMap (fun τ => τ.directMutDataTysAt r) := by
    rw [list_forall2_eraseTyData_eq_mk hbor, hdir_eq]
  have hlc_conc := tyFlattenTargetMatchList_leafCount hfm_conc
  have hlc_sym := tyFlattenTargetMatchList_leafCount hfm_sym
  simp only [List.map_map, Function.comp_def] at hlc_conc hlc_sym
  have hsplit_map :
      ((fd.params.zip arg_llbcs).flatMap fun q => llbcNestedParamMutSlotsAt r q.1.2 q.2).map
        (fun q => dataTyLeafCount (giveBackDataTy [r] q.1)) =
      ((fd.params.zip (argVals.zip arg_llbcs)).flatMap fun q => llbcNestedParamMutSlotsConcrete r q.1.2 q.2.1 q.2.2).map
        (fun q => dataTyLeafCount (giveBackDataTy [r] q.1)) ++
      ((fd.params.zip (argVals.zip arg_llbcs)).flatMap fun q => llbcNestedParamMutSlotsSym r q.1.2 q.2.1 q.2.2).map
        (fun q => dataTyLeafCount (giveBackDataTy [r] q.1)) := by
    rw [hsplit, List.map_append]
  have hleaf_eq :
      (((fd.params.zip arg_llbcs).flatMap fun q => llbcMutProjSlotsAt r q.1.2 q.2).map fun q =>
          dataTyLeafCount (giveBackDataTy [r] q.1)).sum +
        (((fd.params.zip arg_llbcs).flatMap fun q => llbcNestedParamMutSlotsAt r q.1.2 q.2).map fun q =>
          dataTyLeafCount (giveBackDataTy [r] q.1)).sum =
      (((fd.params.map Prod.snd).flatMap fun τ => τ.projMutDataTysAt r).map dataTyLeafCount).sum +
        (((fd.params.map Prod.snd).flatMap (Ty.nestedMutInnerDataTysAt r)).map dataTyLeafCount).sum := by
    rw [hsplit_map, List.sum_append]
    simp only [List.map_append, List.sum_append] at hlc_sym
    omega
  have ⟨_, h_eq⟩ := llbcSlots_list_leafCount_le r hlen
  have ⟨hp_eq, hn_eq⟩ := h_eq hleaf_eq
  dsimp only [FunDecl.mainOutDataTysAt, FunDecl.backOutDataTysAt]
  rw [hbor_eq, List.map_append, hp_eq, hn_eq, List.append_assoc]

private theorem mkNested_pure_facts
    {L L' : Loan → LLBC.Loan} {S' : ShrCtx} {S_sym_in S_sym' : SymCtx}
    {Ω_n : State} {fd : FunDecl} {argVals : List Val} {arg_llbcs : List LLBC.Val}
    {absIds pipeIds : List AbsId}
    {A_in A_out : RegionVar → List Val × List AbsProj}
    {A_in_dir A_in_nest : RegionVar → List Val}
    {P_in P_out : RegionVar → List AbsProj}
    {v_out : Val} {v_ret_llbc : LLBC.Val} {hv_ret : DataVal}
    {muts : List RetMutLeafN} {shrs : List RetShrLeafN}
    {syms : List RetSymLeafN} {symBs : List RetSymBLeafN}
    {inShrs : List (RegionVar × Loan × PosFrac × LLBC.Val)}
    {symShrs allShrs shrRets : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val)}
    (hws2 : wellShapedNested2Sig fd.regions (fd.params.map Prod.snd) fd.retTy = Bool.true)
    (hret_child : retNestedChildMatchesErase fd.regions (fd.params.map Prod.snd) fd.retTy = Bool.true)
    (hpin_nested : ∀ r ∈ fd.regions,
      ProjInputsNested Ω_n r argVals (fd.params.map Prod.snd)
        (A_in_dir r) (A_in_nest r) (A_in r).2 (P_in r))
    (hA_in_vals : ∀ r ∈ fd.regions, (A_in r).1 = A_in_dir r ++ A_in_nest r)
    (hb : RetOutBundleNested fd.retTy v_out A_out P_out v_ret_llbc hv_ret shrRets muts shrs syms symBs)
    (hL_in_dir : ∀ r ∈ fd.regions, ∀ p ∈ (A_in_dir r).flatMap activeBorrowMutTys, L' p.1 = L p.1)
    (hL_inShrs : ∀ x ∈ inShrs, L' x.2.1 = L x.2.1)
    (hperm_all : (allShrs.filter (·.1 != staticRegion)).Perm (inShrs.map (fun x => (x.1, L x.2.1, x.2.2)) ++ symShrs))
    (harg_slots_in : ∀ r ∈ fd.regions,
      List.Forall₂ (fun kp sl => kp.1 = L sl.1 ∧ kp.2 = sl.2)
        (llbcBorrowsOutListAtNested r fd.params arg_llbcs)
        ((A_in_dir r).flatMap activeBorrowMutTys)) :
    let a := mkNested_rsArgs L L' S' S_sym_in S_sym' fd argVals arg_llbcs absIds pipeIds
      A_in A_out A_in_dir A_in_nest P_in P_out v_out v_ret_llbc hv_ret
      muts shrs syms symBs inShrs symShrs allShrs shrRets
    let id_main := fun r => lookupRegionAbsId? (a.absIds.zip a.fd.regions) r |>.getD 0
    let id_pipe := fun r => lookupRegionAbsId? (a.pipeIds.zip a.nestedInner) r |>.getD 0
    (∀ r ∈ a.nestedInner, r ∈ a.fd.regions) ∧
    (∀ r ∈ a.nestedInner, ∀ ρ' ∈ a.outerOf r, ρ' ∈ a.fd.regions ∧ !a.nestedInner.contains ρ' = Bool.true) ∧
    (∀ r, (shrTokAt r a.shrRets).Perm
      (shrTokAt r (a.shrs.map fun e => (e.ρ, e.ℓ_pl, e.q, e.u_pl)) ++ shrTokAt r (a.symBs.flatMap RetSymBLeafN.shrRets))) ∧
    (∀ r, r ≠ staticRegion → (shrTokAt r a.allShrs).Perm
      (shrTokAt r (a.inShrs.map fun x => (x.1, a.L' x.2.1, x.2.2)) ++ shrTokAt r a.symShrs)) ∧
    (∀ r, ∀ v ∈ (a.A_out r).1, ∀ ℓ, v.containsTopBorrowShrRes ℓ = Bool.false) ∧
    (∀ r, ∀ v ∈ (a.A_out r).1, activeBorrowMutTys v = []) ∧
    (∀ r, ∀ p ∈ (a.A_out r).2, p.isProjBorrows = Bool.false ∧ p.isPending = Bool.false) ∧
    (∀ r ∈ a.fd.regions, ∀ w ∈ (a.A_in r).1 ++ (a.A_out r).1, ∀ ℓs p ℓ, ¬ valShrTriples w ℓs p ℓ) ∧
    (∀ r ∈ a.fd.regions, ∀ e ∈ a.shrs, e.ρ = r →
      ∀ edgeOutTys noPureShr,
        (RegionAbs.mk (id_main r) [r] ((a.A_in r).1 ++ (a.A_out r).1) ((a.A_in r).2 ++ (a.A_out r).2)
          (if a.nestedInner.contains r then [id_pipe r] else []) edgeOutTys noPureShr).containsLoanShr e.ℓ_out = Bool.true) ∧
    (∀ m ∈ a.muts, isNestedMutSlot m.τ = Bool.true → m.τ.containsRegion m.ρ = Bool.false) ∧
    (∀ r ∈ a.nestedInner, ∀ m ∈ a.muts, isNestedMutSlot m.τ = Bool.true → m.τ.containsRegion r = Bool.true →
      giveBackDataTy? [r] m.τ = some (eraseTyData m.τ)) ∧
    (∀ r ∈ a.fd.regions, List.Forall₂ (fun kp sl => kp.1 = a.L' sl.1 ∧ kp.2 = sl.2)
      (a.borrowsOutOf r) ((a.A_in_dir r).flatMap activeBorrowMutTys)) :=
  let a := mkNested_rsArgs L L' S' S_sym_in S_sym' fd argVals arg_llbcs absIds pipeIds
    A_in A_out A_in_dir A_in_nest P_in P_out v_out v_ret_llbc hv_ret
    muts shrs syms symBs inShrs symShrs allShrs shrRets
  to_ownAbsList_pure_facts (_S_sym := a.S_sym) (_S_sym' := a.S_sym')
    (absIds := a.absIds) (pipeIds := a.pipeIds) (fd := a.fd)
    (A_in := a.A_in) (A_out := a.A_out)
    (A_in_dir := a.A_in_dir) (A_in_nest := a.A_in_nest) (P_out := a.P_out)
    (v_out := a.v_out) (v_ret_llbc := a.v_ret_llbc) (hv_ret := a.hv_ret)
    (muts := a.muts) (shrs := a.shrs) (syms := a.syms) (symBs := a.symBs)
    (inShrs := a.inShrs) (symShrs := a.symShrs) (allShrs := a.allShrs) (shrRets := a.shrRets)
    (nestedInner := a.nestedInner) (outerOf := a.outerOf) (borrowsOutOf := a.borrowsOutOf)
    rfl rfl hws2 hret_child
    (fun r hr => by
      dsimp only [a, mkNested_rsArgs] at hr ⊢
      rw [ite_true_mk _ _ hr, ite_true_mk _ _ hr, ite_true_mk _ _ hr]
      exact hA_in_vals r hr)
    hb
    (fun r hr p hp => by
      dsimp only [a, mkNested_rsArgs] at hr hp ⊢
      rw [ite_true_mk _ _ hr] at hp
      exact hL_in_dir r hr p hp)
    hL_inShrs hperm_all
    (fun r hr w hw => by
      dsimp only [a, mkNested_rsArgs] at hr hw ⊢
      rw [ite_true_mk _ _ hr, ite_true_mk _ _ hr] at hw
      exact (projInputsNested_vals_projs_wf (hpin_nested r hr)).1 w hw |>.2)
    (fun r hr => by
      dsimp only [a, mkNested_rsArgs] at hr ⊢
      rw [ite_true_mk _ _ hr]
      exact harg_slots_in r hr)

private theorem mkNested_nest_prep
    {Ω_n : State} {fd : FunDecl} {argVals : List Val} {arg_llbcs : List LLBC.Val}
    {A_in : RegionVar → List Val × List AbsProj}
    {A_in_dir A_in_nest : RegionVar → List Val}
    {P_in : RegionVar → List AbsProj} {v_ret_llbc : LLBC.Val}
    (hsub_ni : ∀ r ∈ nestedInnerRegionsOf fd.regions (fd.params.map Prod.snd) fd.retTy, r ∈ fd.regions)
    (hws2 : wellShapedNested2Sig fd.regions (fd.params.map Prod.snd) fd.retTy = Bool.true)
    (hret_child : retNestedChildMatchesErase fd.regions (fd.params.map Prod.snd) fd.retTy = Bool.true)
    (hpin_nested : ∀ r ∈ fd.regions,
      ProjInputsNested Ω_n r argVals (fd.params.map Prod.snd)
        (A_in_dir r) (A_in_nest r) (A_in r).2 (P_in r))
    (h_arg_slots : ∀ r ∈ fd.regions, ∀ ps_dir ps_nest projs_in pipe_in,
      ProjInputsNested Ω_n r argVals (fd.params.map Prod.snd)
        ps_dir ps_nest projs_in pipe_in →
      ((fd.params.zip arg_llbcs).flatMap fun q => llbcNestedParamMutSlotsAt r q.1.2 q.2) =
        ((fd.params.zip (argVals.zip arg_llbcs)).flatMap fun q => llbcNestedParamMutSlotsConcrete r q.1.2 q.2.1 q.2.2) ++
        ((fd.params.zip (argVals.zip arg_llbcs)).flatMap fun q => llbcNestedParamMutSlotsSym r q.1.2 q.2.1 q.2.2)) :
    ∀ r ∈ nestedInnerRegionsOf fd.regions (fd.params.map Prod.snd) fd.retTy,
      (∀ p ∈ llbcLoansAt r fd.retTy v_ret_llbc, isNestedMutSlot p.2 = Bool.false) ∧
      (∀ kp ∈ llbcBorrowsOutListAtNested r fd.params arg_llbcs, isNestedMutSlot kp.2 = Bool.false) ∧
      (((fd.params.zip arg_llbcs).flatMap fun q => llbcMutProjSlotsAt r q.1.2 q.2) = [] ∨
       ((fd.params.zip (argVals.zip arg_llbcs)).flatMap fun q => llbcNestedParamMutSlotsConcrete r q.1.2 q.2.1 q.2.2) ++
       ((fd.params.zip (argVals.zip arg_llbcs)).flatMap fun q => llbcNestedParamMutSlotsSym r q.1.2 q.2.1 q.2.2) = []) ∧
      (llbcMutProjSlotsAt r fd.retTy v_ret_llbc = [] ∨ llbcNestedRetMutProjSlotsAt r fd.retTy v_ret_llbc = []) := fun r hr =>
  funSpecPostNested_rs_mainNest_prep (v_ret_llbc := v_ret_llbc) hr hws2 hret_child
    (h_arg_slots r (hsub_ni r hr) _ _ _ _ (hpin_nested r (hsub_ni r hr)))

private theorem mkNested_out_prep
    {Ω_n : State} {fd : FunDecl} {argVals : List Val} {arg_llbcs : List LLBC.Val}
    {A_in : RegionVar → List Val × List AbsProj}
    {A_in_dir A_in_nest : RegionVar → List Val}
    {P_in : RegionVar → List AbsProj} {v_ret_llbc : LLBC.Val}
    (hpin_nested : ∀ r ∈ fd.regions,
      ProjInputsNested Ω_n r argVals (fd.params.map Prod.snd)
        (A_in_dir r) (A_in_nest r) (A_in r).2 (P_in r))
    (h_arg_slots : ∀ r ∈ fd.regions, ∀ ps_dir ps_nest projs_in pipe_in,
      ProjInputsNested Ω_n r argVals (fd.params.map Prod.snd)
        ps_dir ps_nest projs_in pipe_in →
      ((fd.params.zip arg_llbcs).flatMap fun q => llbcNestedParamMutSlotsAt r q.1.2 q.2) =
        ((fd.params.zip (argVals.zip arg_llbcs)).flatMap fun q => llbcNestedParamMutSlotsConcrete r q.1.2 q.2.1 q.2.2) ++
        ((fd.params.zip (argVals.zip arg_llbcs)).flatMap fun q => llbcNestedParamMutSlotsSym r q.1.2 q.2.1 q.2.2)) :
    ∀ r ∈ fd.regions, (nestedInnerRegionsOf fd.regions (fd.params.map Prod.snd) fd.retTy).contains r = Bool.false →
      (A_in_nest r).flatMap activeBorrowMutTys = [] ∧
      ((fd.params.zip (argVals.zip arg_llbcs)).flatMap fun q => llbcNestedParamMutSlotsSym r q.1.2 q.2.1 q.2.2) = [] ∧
      llbcNestedRetMutProjSlotsAt r fd.retTy v_ret_llbc = [] ∧
      llbcNestedAdtShrSlotsAt r fd.retTy v_ret_llbc = [] ∧
      ((fd.params.zip arg_llbcs).flatMap fun q => llbcNestedAdtShrSlotsAt r q.1.2 q.2) = [] := fun r hr hnf => by
  have hho := funSpecPostNested_rs_mainOut_slots_nil (A_in_dir := A_in_dir) (A_in_nest := A_in_nest)
    (A_in_projs := fun r => (A_in r).2) (P_in := P_in) (v_ret_llbc := v_ret_llbc)
    hr hnf (hpin_nested r hr)
    (h_arg_slots r hr _ _ _ _ (hpin_nested r hr))
  refine ⟨hho.1, hho.2.1, hho.2.2.1, hho.2.2.2.1, ?_⟩
  have hperm := flatMap_append_perm_mk
    (fun q : (Var × Ty) × LLBC.Val => adtShrSlotsAt r q.1.2 q.2)
    (fun q : (Var × Ty) × LLBC.Val => llbcNestedAdtShrSlotsAt r q.1.2 q.2)
    (fd.params.zip arg_llbcs)
  have hlen := congrArg List.length hho.2.2.2.2
  rw [hperm.length_eq, List.length_append] at hlen
  exact List.eq_nil_of_length_eq_zero (by omega)

private theorem mkNested_in_bsr
    {Ω_n : State} {fd : FunDecl} {argVals : List Val}
    {A_in : RegionVar → List Val × List AbsProj}
    {A_in_dir A_in_nest : RegionVar → List Val}
    {P_in : RegionVar → List AbsProj}
    {inShrs : List (RegionVar × Loan × PosFrac × LLBC.Val)}
    (hpin_nested : ∀ r ∈ fd.regions,
      ProjInputsNested Ω_n r argVals (fd.params.map Prod.snd)
        (A_in_dir r) (A_in_nest r) (A_in r).2 (P_in r))
    (hin_shr_reg : ∀ x ∈ inShrs, x.1 ∈ fd.regions)
    (h_in_bsr : ∀ r ∈ fd.regions, ∀ ps_dir ps_nest projs_in pipe_in,
      ProjInputsNested Ω_n r argVals (fd.params.map Prod.snd)
        ps_dir ps_nest projs_in pipe_in →
      ∀ ℓ, (ps_dir ++ ps_nest).any (Val.containsBorrowShrRes ℓ) = Bool.true ↔
        ∃ x ∈ inShrs, x.1 = r ∧ x.2.1 = ℓ) :
    ∀ r, ∀ ℓ, (((if r ∈ fd.regions then A_in_dir r else []) ++
        (if r ∈ fd.regions then A_in_nest r else [])).any (Val.containsTopBorrowShrRes ℓ)) = Bool.true ↔
      ∃ x ∈ inShrs, x.1 = r ∧ x.2.1 = ℓ := fun r ℓ => by
  by_cases hr : r ∈ fd.regions
  · rw [ite_true_mk _ _ hr, ite_true_mk _ _ hr]
    have hno := projInputsNested_vals_no_loanShr (hpin_nested r hr)
    have hany : (A_in_dir r ++ A_in_nest r).any (Val.containsTopBorrowShrRes ℓ) =
        (A_in_dir r ++ A_in_nest r).any (Val.containsBorrowShrRes ℓ) := by
      rw [Bool.eq_iff_iff]; simp only [List.any_eq_true]
      exact ⟨fun ⟨w, hw, hc⟩ => ⟨w, hw,
        (val_containsTopBorrowShrRes_eq_containsBorrowShrRes_of_noLoanShr (hno w hw) ℓ) ▸ hc⟩,
        fun ⟨w, hw, hc⟩ => ⟨w, hw,
        (val_containsTopBorrowShrRes_eq_containsBorrowShrRes_of_noLoanShr (hno w hw) ℓ).symm ▸ hc⟩⟩
    rw [hany]
    exact h_in_bsr r hr _ _ _ _ (hpin_nested r hr) ℓ
  · rw [ite_false_mk _ _ hr, ite_false_mk _ _ hr]
    simp only [List.append_nil, List.any_nil, Bool.false_eq_true]
    exact ⟨False.elim, fun ⟨x, hx, hxr, _⟩ => hr (hxr ▸ hin_shr_reg x hx)⟩

private theorem mkNested_rsIris_ctx
    {_L L' : Loan → LLBC.Loan}
    {ctx ctx' : NestedResCtx GF}
    {fd : FunDecl} {absIds pipeIds : List AbsId}
    {A_in_dir : RegionVar → List Val} {_A_in _A_out : RegionVar → List Val × List AbsProj}
    {P_in : RegionVar → List AbsProj}
    {muts : List RetMutLeafN}
    {resBor : LLBC.Loan → LLBC.Val → ShrList → IProp GF}
    {resLoan : LLBC.Loan → LLBC.Val → ShrList → DataVal → IProp GF}
    {remAbs : RegionVar → List DataVal → IProp GF}
    {remAbsShr : RegionVar → IProp GF}
    {outerChildEdgeShr : RegionVar → RegionVar → IProp GF}
    {inBorLoans : List Loan} {childSlotPairs : List (Loan × SlotKey)}
    (hndR : fd.regions.Nodup)
    (hsub_ni : ∀ r ∈ nestedInnerRegionsOf fd.regions (fd.params.map Prod.snd) fd.retTy, r ∈ fd.regions)
    (hndNI : (nestedInnerRegionsOf fd.regions (fd.params.map Prod.snd) fd.retTy).Nodup)
    (hlenA : absIds.length = fd.regions.length)
    (hlenP : pipeIds.length = (nestedInnerRegionsOf fd.regions (fd.params.map Prod.snd) fd.retTy).length)
    (hnd_ids : (absIds ++ pipeIds).Nodup)
    (hmuts_nd : (muts.map RetMutLeafN.ℓ_out).Nodup)
    (hnd_pairs : (childSlotPairs.map Prod.fst).Nodup)
    (hctx'_eq : ctx' = callNestedCtxExt ctx resBor resLoan remAbs remAbsShr outerChildEdgeShr
      L' fd absIds pipeIds inBorLoans childSlotPairs muts)
    (hinBor_dir : ∀ r ∈ fd.regions, ∀ p ∈ (A_in_dir r).flatMap activeBorrowMutTys,
      isNestedMutSlot p.2 = Bool.true → p.1 ∈ inBorLoans)
    (hinBor_pipe : ∀ r ∈ nestedInnerRegionsOf fd.regions (fd.params.map Prod.snd) fd.retTy,
      ∀ p ∈ P_in r, ∀ ℓ τ, p = .pendingProjLoans ℓ τ [r] → ℓ ∈ inBorLoans)
    (hchildPairs_mem : ∀ r ∈ nestedInnerRegionsOf fd.regions (fd.params.map Prod.snd) fd.retTy,
      ∀ idx (hi : idx < (muts.filter (fun m => isNestedMutSlot m.τ && m.τ.containsRegion r)).length),
        let m := (muts.filter (fun m => isNestedMutSlot m.τ && m.τ.containsRegion r))[idx]
        (m.ℓ_out, SlotKey.childOut ((lookupRegionAbsId? (absIds.zip fd.regions) m.ρ).getD 0)
          ((lookupRegionAbsId? (pipeIds.zip (nestedInnerRegionsOf fd.regions (fd.params.map Prod.snd) fd.retTy)) r).getD 0) idx) ∈ childSlotPairs) :
    let nestedInner := nestedInnerRegionsOf fd.regions (fd.params.map Prod.snd) fd.retTy
    let outerOf := outerRegionsOfInnerTys (fd.params.map Prod.snd) fd.retTy
    (∀ r ∈ fd.regions, ∀ p ∈ (A_in_dir r).flatMap activeBorrowMutTys,
      isNestedMutSlot p.2 = Bool.true → ctx'.resBor p.1 = resBor (L' p.1)) ∧
    (∀ r ∈ nestedInner, ∀ p ∈ P_in r, ∀ ℓ τ, p = .pendingProjLoans ℓ τ [r] → ctx'.resBor ℓ = resBor (L' ℓ)) ∧
    (∀ m ∈ muts, ctx'.resLoan m.ℓ_out = resLoan m.ℓ_pl) ∧
    (∀ r ∈ nestedInner,
      ctx'.consumers (lookupRegionAbsId? (pipeIds.zip nestedInner) r |>.getD 0) =
        [lookupRegionAbsId? (absIds.zip fd.regions) r |>.getD 0]) ∧
    (∀ r ∈ nestedInner, ∀ v, ctx'.remAbs (lookupRegionAbsId? (pipeIds.zip nestedInner) r |>.getD 0)
      (lookupRegionAbsId? (absIds.zip fd.regions) r |>.getD 0) v = remAbs r v) ∧
    (∀ r ∈ nestedInner, ctx'.remAbsShr (lookupRegionAbsId? (pipeIds.zip nestedInner) r |>.getD 0)
      (lookupRegionAbsId? (absIds.zip fd.regions) r |>.getD 0) = remAbsShr r) ∧
    (∀ r ∈ fd.regions, ∀ cid v, ctx'.remAbs (lookupRegionAbsId? (absIds.zip fd.regions) r |>.getD 0) cid v = iprop(emp)) ∧
    (∀ ρ' ∈ fd.regions, ¬ nestedInner.contains ρ' = Bool.true →
      ∀ ρ_in ∈ nestedInner, (outerOf ρ_in).contains ρ' = Bool.true →
        ctx'.remAbsShr (lookupRegionAbsId? (absIds.zip fd.regions) ρ' |>.getD 0)
          (lookupRegionAbsId? (pipeIds.zip nestedInner) ρ_in |>.getD 0) = outerChildEdgeShr ρ' ρ_in) ∧
    (∀ ρ' ∈ fd.regions, ¬ nestedInner.contains ρ' = Bool.true →
      ctx'.consumers (lookupRegionAbsId? (absIds.zip fd.regions) ρ' |>.getD 0) =
        (nestedInner.filter (fun ρ_in => (outerOf ρ_in).contains ρ')).map
          fun ρ_in => lookupRegionAbsId? (pipeIds.zip nestedInner) ρ_in |>.getD 0) ∧
    (∀ r ∈ nestedInner, ctx'.consumers (lookupRegionAbsId? (absIds.zip fd.regions) r |>.getD 0) = []) ∧
    (∀ ρ' ∈ fd.regions, ¬ nestedInner.contains ρ' = Bool.true →
      ∀ ρ_in ∈ nestedInner, (outerOf ρ_in).contains ρ' = Bool.true →
        ctx'.edgeChildTys (lookupRegionAbsId? (absIds.zip fd.regions) ρ' |>.getD 0)
          (lookupRegionAbsId? (pipeIds.zip nestedInner) ρ_in |>.getD 0) = fd.outerEdgeDataTysAt ρ' ρ_in) ∧
    (∀ r ∈ nestedInner, ctx'.childTys (lookupRegionAbsId? (absIds.zip fd.regions) r |>.getD 0) = []) ∧
    (∀ r ∈ nestedInner, ctx'.edgeChildTys (lookupRegionAbsId? (pipeIds.zip nestedInner) r |>.getD 0)
      (lookupRegionAbsId? (absIds.zip fd.regions) r |>.getD 0) = fd.remSlotTysFor r) ∧
    (∀ r ∈ nestedInner,
      ∀ idx (hi : idx < (muts.filter (fun m => isNestedMutSlot m.τ && m.τ.containsRegion r)).length),
        let m := (muts.filter (fun m => isNestedMutSlot m.τ && m.τ.containsRegion r))[idx]
        ctx'.loanChildSlot? m.ℓ_out =
          some (SlotKey.childOut (lookupRegionAbsId? (absIds.zip fd.regions) m.ρ |>.getD 0)
            (lookupRegionAbsId? (pipeIds.zip nestedInner) r |>.getD 0) idx)) := by
  intro nestedInner outerOf
  have hnd_abs : absIds.Nodup := (List.nodup_append.mp hnd_ids).1
  have hnd_pipe : pipeIds.Nodup := (List.nodup_append.mp hnd_ids).2.1
  have hdisj_ap : ∀ x ∈ absIds, x ∉ pipeIds :=
    fun x hx hp => (List.nodup_append.mp hnd_ids).2.2 x hx x hp rfl
  have hid_p_eq : ∀ {r}, r ∈ nestedInner → ∃ i, ∃ (hi : i < nestedInner.length),
      nestedInner[i] = r ∧ (lookupRegionAbsId? (pipeIds.zip nestedInner) r).getD 0 = pipeIds[i]'(hlenP ▸ hi) := by
    intro r hr
    obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.mp hr
    obtain ⟨_, _, hgd, hlk⟩ := lookupRegionAbsId?_mem_getD hndNI hlenP hr
    have hzip := lookupRegionAbsId?_of_nodup_zip hndNI hlenP i hi
    rw [hget] at hzip
    refine ⟨i, hi, hget, ?_⟩
    rw [hgd]; rw [hzip] at hlk; cases hlk; rfl
  have hid_m_eq : ∀ {r}, r ∈ fd.regions → ∃ i, ∃ (hi : i < fd.regions.length),
      fd.regions[i] = r ∧ (lookupRegionAbsId? (absIds.zip fd.regions) r).getD 0 = absIds[i]'(hlenA ▸ hi) := by
    intro r hr
    obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.mp hr
    obtain ⟨_, _, hgd, hlk⟩ := lookupRegionAbsId?_mem_getD hndR hlenA hr
    have hzip := lookupRegionAbsId?_of_nodup_zip hndR hlenA i hi
    rw [hget] at hzip
    refine ⟨i, hi, hget, ?_⟩
    rw [hgd]; rw [hzip] at hlk; cases hlk; rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro r hr p hp hnest
    have hmem := hinBor_dir r hr p hp hnest
    rw [hctx'_eq]; dsimp only [callNestedCtxExt]
    simp only [List.contains_iff_mem.mpr hmem, ↓reduceIte]
  · intro r hr p hp ℓ τ hpeq
    have hmem := hinBor_pipe r hr p hp ℓ τ hpeq
    rw [hctx'_eq]; dsimp only [callNestedCtxExt]
    simp only [List.contains_iff_mem.mpr hmem, ↓reduceIte]
  · intro m hm
    rw [hctx'_eq]; dsimp only [callNestedCtxExt]
    rw [find?_muts_mem_mk hmuts_nd hm]
  · intro r hr
    obtain ⟨i, hi, hget, hid_p⟩ := hid_p_eq hr
    rw [hctx'_eq]; dsimp only [callNestedCtxExt]
    rw [hid_p, find?_zip_fst_eq_mk hnd_pipe hlenP i (hlenP ▸ hi)]
    dsimp only; rw [hget]
  · intro r hr v
    obtain ⟨i, hi, hget, hid_p⟩ := hid_p_eq hr
    rw [hctx'_eq]; dsimp only [callNestedCtxExt]
    rw [hid_p, find?_zip_fst_eq_mk hnd_pipe hlenP i (hlenP ▸ hi)]
    dsimp only; rw [hget]; simp only [beq_self_eq_true, ↓reduceIte]
  · intro r hr
    obtain ⟨i, hi, hget, hid_p⟩ := hid_p_eq hr
    rw [hctx'_eq]; dsimp only [callNestedCtxExt]
    rw [hid_p, find?_zip_fst_eq_mk hnd_pipe hlenP i (hlenP ▸ hi)]
    dsimp only; rw [hget]; simp only [beq_self_eq_true, ↓reduceIte]
  · intro r hr cid v
    obtain ⟨i, hi, _, hid_m⟩ := hid_m_eq hr
    have hnot_p : absIds[i]'(hlenA ▸ hi) ∉ pipeIds := hdisj_ap _ (List.getElem_mem _)
    rw [hctx'_eq]; dsimp only [callNestedCtxExt]
    rw [hid_m, find?_zip_fst_none_mk hnot_p, find?_zip_fst_eq_mk hnd_abs hlenA i (hlenA ▸ hi)]
  · intro ρ' hρ' hnni ρ_in hρ_in _
    obtain ⟨i, hi, hget_m, hid_m⟩ := hid_m_eq hρ'
    obtain ⟨j, hj, hget_p, hid_p⟩ := hid_p_eq hρ_in
    have hnot_p : absIds[i]'(hlenA ▸ hi) ∉ pipeIds := hdisj_ap _ (List.getElem_mem _)
    have hn_f : nestedInner.contains ρ' = Bool.false := Bool.eq_false_iff.mpr hnni
    rw [hctx'_eq]; dsimp only [callNestedCtxExt]
    rw [hid_m, find?_zip_fst_none_mk hnot_p, find?_zip_fst_eq_mk hnd_abs hlenA i (hlenA ▸ hi)]
    dsimp only; rw [hget_m, hn_f]; simp only [Bool.false_eq_true, ↓reduceIte]
    rw [hid_p, find?_zip_fst_eq_mk hnd_pipe hlenP j (hlenP ▸ hj)]
    dsimp only; rw [hget_p]
  · intro ρ' hρ' hnni
    obtain ⟨i, hi, hget_m, hid_m⟩ := hid_m_eq hρ'
    have hnot_p : absIds[i]'(hlenA ▸ hi) ∉ pipeIds := hdisj_ap _ (List.getElem_mem _)
    have hn_f : nestedInner.contains ρ' = Bool.false := Bool.eq_false_iff.mpr hnni
    rw [hctx'_eq]; dsimp only [callNestedCtxExt]
    rw [hid_m, find?_zip_fst_none_mk hnot_p, find?_zip_fst_eq_mk hnd_abs hlenA i (hlenA ▸ hi)]
    dsimp only; rw [hget_m, hn_f]; simp only [Bool.false_eq_true, ↓reduceIte]
    suffices hgen : ∀ l : List RegionVar, (∀ r_in ∈ l, r_in ∈ nestedInner) →
        l.filterMap (lookupRegionAbsId? (pipeIds.zip nestedInner)) =
          l.map fun r_in => (lookupRegionAbsId? (pipeIds.zip nestedInner) r_in).getD 0 from
      hgen _ (fun r_in hmem => (List.mem_filter.mp hmem).1)
    intro l hl
    induction l with
    | nil => rfl
    | cons x xs ih =>
      obtain ⟨_, _, hgd, hlk⟩ := lookupRegionAbsId?_mem_getD hndNI hlenP (hl x List.mem_cons_self)
      rw [List.filterMap_cons, List.map_cons, hlk]
      dsimp only
      rw [← hgd]
      exact congrArg (_ :: ·) (ih fun y hy => hl y (List.mem_cons_of_mem _ hy))
  · intro r hr
    obtain ⟨i, hi, hget_m, hid_m⟩ := hid_m_eq (hsub_ni r hr)
    have hnot_p : absIds[i]'(hlenA ▸ hi) ∉ pipeIds := hdisj_ap _ (List.getElem_mem _)
    have hn_t : nestedInner.contains r = Bool.true := List.contains_iff_mem.mpr hr
    rw [hctx'_eq]; dsimp only [callNestedCtxExt]
    rw [hid_m, find?_zip_fst_none_mk hnot_p, find?_zip_fst_eq_mk hnd_abs hlenA i (hlenA ▸ hi)]
    dsimp only; rw [hget_m, hn_t]; simp only [↓reduceIte]
  · intro ρ' hρ' hnni ρ_in hρ_in ho
    obtain ⟨i, hi, hget_m, hid_m⟩ := hid_m_eq hρ'
    obtain ⟨j, hj, hget_p, hid_p⟩ := hid_p_eq hρ_in
    have hnot_p : absIds[i]'(hlenA ▸ hi) ∉ pipeIds := hdisj_ap _ (List.getElem_mem _)
    have hn_f : nestedInner.contains ρ' = Bool.false := Bool.eq_false_iff.mpr hnni
    rw [hctx'_eq]; dsimp only [callNestedCtxExt]
    rw [hid_m, find?_zip_fst_none_mk hnot_p, find?_zip_fst_eq_mk hnd_abs hlenA i (hlenA ▸ hi)]
    dsimp only; rw [hget_m, hn_f]; simp only [Bool.false_eq_true, ↓reduceIte]
    rw [hid_p, find?_zip_fst_eq_mk hnd_pipe hlenP j (hlenP ▸ hj)]
    dsimp only; rw [hget_p]; simp only [show (outerRegionsOfInnerTys (fd.params.map Prod.snd) fd.retTy ρ_in).contains ρ' = Bool.true from ho, ↓reduceIte]
  · intro r hr
    obtain ⟨i, hi, hget_m, hid_m⟩ := hid_m_eq (hsub_ni r hr)
    have hnot_p : absIds[i]'(hlenA ▸ hi) ∉ pipeIds := hdisj_ap _ (List.getElem_mem _)
    have hn_t : nestedInner.contains r = Bool.true := List.contains_iff_mem.mpr hr
    dsimp only [NestedResCtx.childTys]
    rw [hctx'_eq]; dsimp only [callNestedCtxExt]
    rw [hid_m, find?_zip_fst_none_mk hnot_p, find?_zip_fst_eq_mk hnd_abs hlenA i (hlenA ▸ hi)]
    dsimp only; rw [hget_m, hn_t]; simp only [↓reduceIte]; rfl
  · intro r hr
    obtain ⟨i, hi, hget_p, hid_p⟩ := hid_p_eq hr
    rw [hctx'_eq]; dsimp only [callNestedCtxExt]
    rw [hid_p, find?_zip_fst_eq_mk hnd_pipe hlenP i (hlenP ▸ hi)]
    dsimp only; rw [hget_p]; simp only [beq_self_eq_true, ↓reduceIte]
  · intro r hr idx hi
    rw [hctx'_eq]; dsimp only [callNestedCtxExt]
    rw [find?_pairs_mem_mk hnd_pairs (hchildPairs_mem r hr idx hi)]

private theorem mkNested_rsIris_pure_aux
    {L L' : Loan → LLBC.Loan} {S' : ShrCtx} {_S_sym S_sym_in S_sym' : SymCtx}
    {Ω_n : State} {fd : FunDecl} {argVals : List Val} {arg_llbcs : List LLBC.Val}
    {absIds pipeIds : List AbsId}
    {A_in A_out : RegionVar → List Val × List AbsProj}
    {A_in_dir A_in_nest : RegionVar → List Val}
    {P_in P_out : RegionVar → List AbsProj}
    {v_out : Val} {v_ret_llbc : LLBC.Val} {hv_ret : DataVal}
    {muts : List RetMutLeafN} {shrs : List RetShrLeafN} {syms : List RetSymLeafN} {symBs : List RetSymBLeafN}
    {inShrs : List (RegionVar × Loan × PosFrac × LLBC.Val)}
    {symShrs allShrs shrRets : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val)}
    {childSlotPairs : List (Loan × SlotKey)}
    (hndNI : (nestedInnerRegionsOf fd.regions (fd.params.map Prod.snd) fd.retTy).Nodup)
    (hws2 : wellShapedNested2Sig fd.regions (fd.params.map Prod.snd) fd.retTy = Bool.true)
    (hret_child : retNestedChildMatchesErase fd.regions (fd.params.map Prod.snd) fd.retTy = Bool.true)
    (hret_regs : ∀ ρ ∈ fd.retTy.nonStaticRegions, ρ ∈ fd.regions)
    (hpin_nested : ∀ r ∈ fd.regions,
      ProjInputsNested Ω_n r argVals (fd.params.map Prod.snd)
        (A_in_dir r) (A_in_nest r) (A_in r).2 (P_in r))
    (hA_in_vals : ∀ r ∈ fd.regions, (A_in r).1 = A_in_dir r ++ A_in_nest r)
    (hb : RetOutBundleNested fd.retTy v_out A_out P_out v_ret_llbc hv_ret shrRets muts shrs syms symBs)
    (hm_info : ∀ m ∈ muts, m.ρ ∈ fd.retTy.allRegions)
    (hL_in_dir : ∀ r ∈ fd.regions, ∀ p ∈ (A_in_dir r).flatMap activeBorrowMutTys, L' p.1 = L p.1)
    (hL_inShrs : ∀ x ∈ inShrs, L' x.2.1 = L x.2.1)
    (hperm_all : (allShrs.filter (·.1 != staticRegion)).Perm (inShrs.map (fun x => (x.1, L x.2.1, x.2.2)) ++ symShrs))
    (harg_slots_in : ∀ r ∈ fd.regions,
      List.Forall₂ (fun kp sl => kp.1 = L sl.1 ∧ kp.2 = sl.2)
        (llbcBorrowsOutListAtNested r fd.params arg_llbcs)
        ((A_in_dir r).flatMap activeBorrowMutTys))
    (hchildPairs_eq : childSlotPairs = (nestedInnerRegionsOf fd.regions (fd.params.map Prod.snd) fd.retTy).flatMap fun r =>
      (muts.filter (fun m => isNestedMutSlot m.τ && m.τ.containsRegion r)).mapIdx fun idx m =>
        (m.ℓ_out, SlotKey.childOut ((lookupRegionAbsId? (absIds.zip fd.regions) m.ρ).getD 0)
          ((lookupRegionAbsId? (pipeIds.zip (nestedInnerRegionsOf fd.regions (fd.params.map Prod.snd) fd.retTy)) r).getD 0) idx)) :
    (∀ r p, p ∈ (A_out r).2 → p.isProjBorrows = Bool.false ∧ p.isPending = Bool.false) ∧
    (childSlotPairs.map Prod.fst).Nodup := by
  obtain ⟨_, _, _, _, _, _, hno_pb_out, _, _, hmut_noself, hmut_gb, _⟩ :=
    mkNested_pure_facts (L := L) (L' := L') (S' := S') (S_sym_in := S_sym_in) (S_sym' := S_sym')
      (absIds := absIds) (pipeIds := pipeIds) (P_in := P_in)
      hws2 hret_child hpin_nested hA_in_vals hb hL_in_dir hL_inShrs hperm_all harg_slots_in
  refine ⟨hno_pb_out, ?_⟩
  rw [hchildPairs_eq]
  dsimp only [mkNested_rsArgs] at hmut_noself hmut_gb
  exact childSlotPairs_nodup_fst_mk hws2 hret_regs hb.muts_out_nodup
    hm_info hmut_noself hmut_gb hb.outer_child_tys_eq
    (fun r => (lookupRegionAbsId? (absIds.zip fd.regions) r).getD 0)
    (fun r => (lookupRegionAbsId? (pipeIds.zip (nestedInnerRegionsOf fd.regions (fd.params.map Prod.snd) fd.retTy)) r).getD 0)
    hndNI

private theorem mkNested_arg_pm_nest
    {γt : LLBC.ThreadId}
    {L : Loan → LLBC.Loan}
    {ctx' : NestedResCtx GF}
    {Ω_n : State} {fd : FunDecl} {argVals : List Val} {arg_llbcs : List LLBC.Val}
    {A_in : RegionVar → List Val × List AbsProj}
    {A_in_dir A_in_nest : RegionVar → List Val}
    {P_in : RegionVar → List AbsProj}
    (hpin_nested : ∀ r ∈ fd.regions,
      ProjInputsNested Ω_n r argVals (fd.params.map Prod.snd)
        (A_in_dir r) (A_in_nest r) (A_in r).2 (P_in r))
    (h_ext_pm_nest : ∀ r ∈ fd.regions, ∀ ps_dir ps_nest projs_in pipe_in,
      ProjInputsNested Ω_n r argVals (fd.params.map Prod.snd)
        ps_dir ps_nest projs_in pipe_in →
      ∀ (ctx_cur : NestedResCtx GF) (hvs : List DataVal),
        hvs.length = ((fd.params.zip (argVals.zip arg_llbcs)).flatMap fun q =>
          llbcNestedParamMutSlotsConcrete r q.1.2 q.2.1 q.2.2).length →
        concreteProjMut (GF := GF) γt r ((fd.params.zip (argVals.zip arg_llbcs)).flatMap fun q =>
          llbcNestedParamMutSlotsConcrete r q.1.2 q.2.1 q.2.2) hvs ⊢
          absMutBorrowOutputsNested (GF := GF) γt L ctx_cur
            (ps_nest.flatMap activeBorrowMutTys)
            (flattenDataValsToTys
              (((fd.params.zip (argVals.zip arg_llbcs)).flatMap fun q =>
                llbcNestedParamMutSlotsConcrete r q.1.2 q.2.1 q.2.2).map fun q => giveBackDataTy [r] q.1)
              ((ps_nest.flatMap activeBorrowMutTys).map fun p => eraseTyData p.2) hvs)) :
    ∀ r ∈ fd.regions, ∀ (hvs : List DataVal),
      hvs.length = ((fd.params.zip (argVals.zip arg_llbcs)).flatMap fun q =>
        llbcNestedParamMutSlotsConcrete r q.1.2 q.2.1 q.2.2).length →
      concreteProjMut (GF := GF) γt r ((fd.params.zip (argVals.zip arg_llbcs)).flatMap fun q =>
        llbcNestedParamMutSlotsConcrete r q.1.2 q.2.1 q.2.2) hvs ⊢
        absMutBorrowOutputsNested (GF := GF) γt L ctx'
          ((A_in_nest r).flatMap activeBorrowMutTys)
          (flattenDataValsToTys
            (((fd.params.zip (argVals.zip arg_llbcs)).flatMap fun q =>
              llbcNestedParamMutSlotsConcrete r q.1.2 q.2.1 q.2.2).map fun q => giveBackDataTy [r] q.1)
            (((A_in_nest r).flatMap activeBorrowMutTys).map fun p => eraseTyData p.2) hvs) := fun r hr hvs hlen =>
  h_ext_pm_nest r hr _ _ _ _ (hpin_nested r hr) ctx' hvs hlen

private theorem mkNested_arg_pm_out
    {γt : LLBC.ThreadId}
    {S_sym S_sym_in : SymCtx}
    {Ω_n : State} {fd : FunDecl} {argVals : List Val} {arg_llbcs : List LLBC.Val}
    {A_in : RegionVar → List Val × List AbsProj}
    {A_in_dir A_in_nest : RegionVar → List Val}
    {P_in : RegionVar → List AbsProj}
    (hpin_nested : ∀ r ∈ fd.regions,
      ProjInputsNested Ω_n r argVals (fd.params.map Prod.snd)
        (A_in_dir r) (A_in_nest r) (A_in r).2 (P_in r))
    (hS_sym_in_projs : ∀ r ∈ fd.regions, ∀ p ∈ (A_in r).2, S_sym_in p.symId = S_sym p.symId)
    (h_ext_pm_out : ∀ r ∈ fd.regions, ∀ ps_dir ps_nest projs_in pipe_in,
      ProjInputsNested Ω_n r argVals (fd.params.map Prod.snd)
        ps_dir ps_nest projs_in pipe_in →
      ∀ hvs : List DataVal,
        hvs.length = (((fd.params.zip arg_llbcs).flatMap fun q => llbcMutProjSlotsAt r q.1.2 q.2) ++
          ((fd.params.zip (argVals.zip arg_llbcs)).flatMap fun q =>
            llbcNestedParamMutSlotsSym r q.1.2 q.2.1 q.2.2)).length →
        concreteProjMut (GF := GF) γt r (((fd.params.zip arg_llbcs).flatMap fun q => llbcMutProjSlotsAt r q.1.2 q.2) ++
          ((fd.params.zip (argVals.zip arg_llbcs)).flatMap fun q =>
            llbcNestedParamMutSlotsSym r q.1.2 q.2.1 q.2.2)) hvs ⊢
          absProjMutOutputs (GF := GF) γt S_sym projs_in
            (flattenDataValsToTys
              ((((fd.params.zip arg_llbcs).flatMap fun q => llbcMutProjSlotsAt r q.1.2 q.2) ++
                ((fd.params.zip (argVals.zip arg_llbcs)).flatMap fun q =>
                  llbcNestedParamMutSlotsSym r q.1.2 q.2.1 q.2.2)).map fun q => giveBackDataTy [r] q.1)
              ((projs_in.filterMap AbsProj.projBorrowsSlotData?).map Prod.snd) hvs)) :
    ∀ r ∈ fd.regions, ∀ hvs : List DataVal,
      hvs.length = (((fd.params.zip arg_llbcs).flatMap fun q => llbcMutProjSlotsAt r q.1.2 q.2) ++
        ((fd.params.zip (argVals.zip arg_llbcs)).flatMap fun q =>
          llbcNestedParamMutSlotsSym r q.1.2 q.2.1 q.2.2)).length →
      concreteProjMut (GF := GF) γt r (((fd.params.zip arg_llbcs).flatMap fun q => llbcMutProjSlotsAt r q.1.2 q.2) ++
        ((fd.params.zip (argVals.zip arg_llbcs)).flatMap fun q =>
          llbcNestedParamMutSlotsSym r q.1.2 q.2.1 q.2.2)) hvs ⊢
        absProjMutOutputs (GF := GF) γt S_sym_in (A_in r).2
          (flattenDataValsToTys
            ((((fd.params.zip arg_llbcs).flatMap fun q => llbcMutProjSlotsAt r q.1.2 q.2) ++
              ((fd.params.zip (argVals.zip arg_llbcs)).flatMap fun q =>
                llbcNestedParamMutSlotsSym r q.1.2 q.2.1 q.2.2)).map fun q => giveBackDataTy [r] q.1)
            (((A_in r).2.filterMap AbsProj.projBorrowsSlotData?).map Prod.snd) hvs) := by
  intro r hr hvs hlen
  refine (h_ext_pm_out r hr _ _ _ _ (hpin_nested r hr) hvs hlen).trans ?_
  exact absProjMutOutputs_congr_symCtx fun σ τ R hm _ =>
    hS_sym_in_projs r hr (.projBorrows σ τ R) hm

private theorem mkNested_arg_ps_out
    {γt : LLBC.ThreadId}
    {S_sym S_sym_in : SymCtx}
    {Ω_n : State} {fd : FunDecl} {argVals : List Val} {arg_llbcs : List LLBC.Val}
    {A_in : RegionVar → List Val × List AbsProj}
    {A_in_dir A_in_nest : RegionVar → List Val}
    {P_in : RegionVar → List AbsProj}
    {symShrs : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val)}
    (hpin_nested : ∀ r ∈ fd.regions,
      ProjInputsNested Ω_n r argVals (fd.params.map Prod.snd)
        (A_in_dir r) (A_in_nest r) (A_in r).2 (P_in r))
    (hS_sym_in_projs : ∀ r ∈ fd.regions, ∀ p ∈ (A_in r).2, S_sym_in p.symId = S_sym p.symId)
    (h_ext_ps_out : ∀ r ∈ fd.regions, ∀ ps_dir ps_nest projs_in pipe_in,
      ProjInputsNested Ω_n r argVals (fd.params.map Prod.snd)
        ps_dir ps_nest projs_in pipe_in →
      rawShrTokBag (GF := GF) γt (shrTokAt r symShrs) ∗
        concreteProjShr γt r ((fd.params.zip arg_llbcs).flatMap fun q =>
          adtShrSlotsAt r q.1.2 q.2 ++ llbcNestedAdtShrSlotsAt r q.1.2 q.2) ⊢
        absProjShrOutputs (GF := GF) γt S_sym projs_in) :
    ∀ r, rawShrTokBag (GF := GF) γt (shrTokAt r symShrs) ∗
      concreteProjShr γt r
        (((fd.params.zip arg_llbcs).flatMap fun q => adtShrSlotsAt r q.1.2 q.2) ++
         ((fd.params.zip arg_llbcs).flatMap fun q => llbcNestedAdtShrSlotsAt r q.1.2 q.2)) ⊢
      absProjShrOutputs (GF := GF) γt S_sym_in (if r ∈ fd.regions then A_in r else ([], [])).2 := by
  intro r
  by_cases hr : r ∈ fd.regions
  · rw [ite_true_mk _ _ hr]
    have hperm_ps : (((fd.params.zip arg_llbcs).flatMap fun q => adtShrSlotsAt r q.1.2 q.2) ++
        ((fd.params.zip arg_llbcs).flatMap fun q => llbcNestedAdtShrSlotsAt r q.1.2 q.2)).Perm
        ((fd.params.zip arg_llbcs).flatMap fun q =>
          adtShrSlotsAt r q.1.2 q.2 ++ llbcNestedAdtShrSlotsAt r q.1.2 q.2) :=
      (flatMap_append_perm_mk
        (fun q : (Var × Ty) × LLBC.Val => adtShrSlotsAt r q.1.2 q.2)
        (fun q : (Var × Ty) × LLBC.Val => llbcNestedAdtShrSlotsAt r q.1.2 q.2)
        (fd.params.zip arg_llbcs)).symm
    refine (BI.sep_mono .rfl (concreteProjShr_perm_mk hperm_ps).1).trans ?_
    refine (h_ext_ps_out r hr _ _ _ _ (hpin_nested r hr)).trans ?_
    exact absProjShrOutputs_congr_symCtx fun σ τ R hm =>
      hS_sym_in_projs r hr (.projBorrows σ τ R) hm
  · rw [ite_false_mk _ _ hr]; simp only [absProjShrOutputs]
    iintro H; iclear H; exact .rfl

private theorem mkNested_rsIris_pm_nest
    {γt : LLBC.ThreadId}
    {L L' : Loan → LLBC.Loan} {S' : ShrCtx} {S_sym_in S_sym' : SymCtx}
    {ctx' : NestedResCtx GF}
    {fd : FunDecl} {argVals : List Val} {arg_llbcs : List LLBC.Val}
    {absIds pipeIds : List AbsId}
    {A_in A_out : RegionVar → List Val × List AbsProj}
    {A_in_dir A_in_nest : RegionVar → List Val}
    {P_in P_out : RegionVar → List AbsProj}
    {v_out : Val} {v_ret_llbc : LLBC.Val} {hv_ret : DataVal}
    {muts : List RetMutLeafN} {shrs : List RetShrLeafN} {syms : List RetSymLeafN} {symBs : List RetSymBLeafN}
    {inShrs : List (RegionVar × Loan × PosFrac × LLBC.Val)}
    {symShrs allShrs shrRets : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val)}
    {a : NestedCallRsArgs}
    (ha : a = mkNested_rsArgs L L' S' S_sym_in S_sym' fd argVals arg_llbcs absIds pipeIds
      A_in A_out A_in_dir A_in_nest P_in P_out v_out v_ret_llbc hv_ret
      muts shrs syms symBs inShrs symShrs allShrs shrRets)
    (h_pm_nest : ∀ r ∈ fd.regions, ∀ (hvs : List DataVal),
      hvs.length = ((fd.params.zip (argVals.zip arg_llbcs)).flatMap fun q =>
        llbcNestedParamMutSlotsConcrete r q.1.2 q.2.1 q.2.2).length →
      concreteProjMut (GF := GF) γt r ((fd.params.zip (argVals.zip arg_llbcs)).flatMap fun q =>
        llbcNestedParamMutSlotsConcrete r q.1.2 q.2.1 q.2.2) hvs ⊢
        absMutBorrowOutputsNested (GF := GF) γt L ctx'
          ((A_in_nest r).flatMap activeBorrowMutTys)
          (flattenDataValsToTys
            (((fd.params.zip (argVals.zip arg_llbcs)).flatMap fun q =>
              llbcNestedParamMutSlotsConcrete r q.1.2 q.2.1 q.2.2).map fun q => giveBackDataTy [r] q.1)
            (((A_in_nest r).flatMap activeBorrowMutTys).map fun p => eraseTyData p.2) hvs)) :
    ∀ r ∈ a.fd.regions, ∀ hvs, hvs.length = (a.projMutOutNestConcOf r).length →
      concreteProjMut (GF := GF) γt r (a.projMutOutNestConcOf r) hvs ⊢
        absMutBorrowOutputsNested (GF := GF) γt a.L ctx'
          ((a.A_in_nest r).flatMap activeBorrowMutTys)
          (flattenDataValsToTys
            ((a.projMutOutNestConcOf r).map fun q => giveBackDataTy [r] q.1)
            (((a.A_in_nest r).flatMap activeBorrowMutTys).map fun p => eraseTyData p.2) hvs) := by
  intro r hr hvs hlen
  subst ha
  dsimp only [mkNested_rsArgs] at hr hlen ⊢
  rw [ite_true_mk _ _ hr]
  exact h_pm_nest r hr hvs hlen

private theorem mkNested_rsIris_pm_out
    {γt : LLBC.ThreadId}
    {L L' : Loan → LLBC.Loan} {S' : ShrCtx} {S_sym_in S_sym' : SymCtx}
    {fd : FunDecl} {argVals : List Val} {arg_llbcs : List LLBC.Val}
    {absIds pipeIds : List AbsId}
    {A_in A_out : RegionVar → List Val × List AbsProj}
    {A_in_dir A_in_nest : RegionVar → List Val}
    {P_in P_out : RegionVar → List AbsProj}
    {v_out : Val} {v_ret_llbc : LLBC.Val} {hv_ret : DataVal}
    {muts : List RetMutLeafN} {shrs : List RetShrLeafN} {syms : List RetSymLeafN} {symBs : List RetSymBLeafN}
    {inShrs : List (RegionVar × Loan × PosFrac × LLBC.Val)}
    {symShrs allShrs shrRets : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val)}
    {a : NestedCallRsArgs}
    (ha : a = mkNested_rsArgs L L' S' S_sym_in S_sym' fd argVals arg_llbcs absIds pipeIds
      A_in A_out A_in_dir A_in_nest P_in P_out v_out v_ret_llbc hv_ret
      muts shrs syms symBs inShrs symShrs allShrs shrRets)
    (h_pm_out : ∀ r ∈ fd.regions, ∀ hvs : List DataVal,
      hvs.length = (((fd.params.zip arg_llbcs).flatMap fun q => llbcMutProjSlotsAt r q.1.2 q.2) ++
        ((fd.params.zip (argVals.zip arg_llbcs)).flatMap fun q =>
          llbcNestedParamMutSlotsSym r q.1.2 q.2.1 q.2.2)).length →
      concreteProjMut (GF := GF) γt r (((fd.params.zip arg_llbcs).flatMap fun q => llbcMutProjSlotsAt r q.1.2 q.2) ++
        ((fd.params.zip (argVals.zip arg_llbcs)).flatMap fun q =>
          llbcNestedParamMutSlotsSym r q.1.2 q.2.1 q.2.2)) hvs ⊢
        absProjMutOutputs (GF := GF) γt S_sym_in (A_in r).2
          (flattenDataValsToTys
            ((((fd.params.zip arg_llbcs).flatMap fun q => llbcMutProjSlotsAt r q.1.2 q.2) ++
              ((fd.params.zip (argVals.zip arg_llbcs)).flatMap fun q =>
                llbcNestedParamMutSlotsSym r q.1.2 q.2.1 q.2.2)).map fun q => giveBackDataTy [r] q.1)
            (((A_in r).2.filterMap AbsProj.projBorrowsSlotData?).map Prod.snd) hvs)) :
    ∀ r ∈ a.fd.regions, ∀ hvs, hvs.length = (a.projMutOutDirOf r ++ a.projMutOutNestSymOf r).length →
      concreteProjMut (GF := GF) γt r (a.projMutOutDirOf r ++ a.projMutOutNestSymOf r) hvs ⊢
        absProjMutOutputs (GF := GF) γt a.S_sym (a.A_in r).2
          (flattenDataValsToTys
            ((a.projMutOutDirOf r ++ a.projMutOutNestSymOf r).map fun q => giveBackDataTy [r] q.1)
            (((a.A_in r).2.filterMap AbsProj.projBorrowsSlotData?).map Prod.snd) hvs) := by
  intro r hr hvs hlen
  subst ha
  dsimp only [mkNested_rsArgs] at hr hlen ⊢
  rw [ite_true_mk _ _ hr]
  exact h_pm_out r hr hvs hlen

private theorem mkNested_rsIris_ps_out
    {γt : LLBC.ThreadId}
    {L L' : Loan → LLBC.Loan} {S' : ShrCtx} {S_sym_in S_sym' : SymCtx}
    {fd : FunDecl} {argVals : List Val} {arg_llbcs : List LLBC.Val}
    {absIds pipeIds : List AbsId}
    {A_in A_out : RegionVar → List Val × List AbsProj}
    {A_in_dir A_in_nest : RegionVar → List Val}
    {P_in P_out : RegionVar → List AbsProj}
    {v_out : Val} {v_ret_llbc : LLBC.Val} {hv_ret : DataVal}
    {muts : List RetMutLeafN} {shrs : List RetShrLeafN} {syms : List RetSymLeafN} {symBs : List RetSymBLeafN}
    {inShrs : List (RegionVar × Loan × PosFrac × LLBC.Val)}
    {symShrs allShrs shrRets : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val)}
    {a : NestedCallRsArgs}
    (ha : a = mkNested_rsArgs L L' S' S_sym_in S_sym' fd argVals arg_llbcs absIds pipeIds
      A_in A_out A_in_dir A_in_nest P_in P_out v_out v_ret_llbc hv_ret
      muts shrs syms symBs inShrs symShrs allShrs shrRets)
    (h_ps_out : ∀ r, rawShrTokBag (GF := GF) γt (shrTokAt r symShrs) ∗
      concreteProjShr γt r
        (((fd.params.zip arg_llbcs).flatMap fun q => adtShrSlotsAt r q.1.2 q.2) ++
         ((fd.params.zip arg_llbcs).flatMap fun q => llbcNestedAdtShrSlotsAt r q.1.2 q.2)) ⊢
      absProjShrOutputs (GF := GF) γt S_sym_in (if r ∈ fd.regions then A_in r else ([], [])).2) :
    ∀ r, rawShrTokBag (GF := GF) γt (shrTokAt r a.symShrs) ∗
      concreteProjShr γt r (a.projShrOutDirOf r ++ a.projShrOutNestOf r) ⊢
      absProjShrOutputs γt a.S_sym (a.A_in r).2 := by
  intro r
  subst ha
  dsimp only [mkNested_rsArgs]
  exact h_ps_out r

private theorem mkNested_rsIris_ret_pm_in
    {γt : LLBC.ThreadId}
    {L L' : Loan → LLBC.Loan} {S' : ShrCtx} {S_sym_in S_sym' : SymCtx}
    {fd : FunDecl} {argVals : List Val} {arg_llbcs : List LLBC.Val}
    {absIds pipeIds : List AbsId}
    {A_in A_out : RegionVar → List Val × List AbsProj}
    {A_in_dir A_in_nest : RegionVar → List Val}
    {P_in P_out : RegionVar → List AbsProj}
    {v_out : Val} {v_ret_llbc : LLBC.Val} {hv_ret : DataVal}
    {muts : List RetMutLeafN} {shrs : List RetShrLeafN} {syms : List RetSymLeafN} {symBs : List RetSymBLeafN}
    {inShrs : List (RegionVar × Loan × PosFrac × LLBC.Val)}
    {symShrs allShrs shrRets : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val)}
    {a : NestedCallRsArgs}
    (ha : a = mkNested_rsArgs L L' S' S_sym_in S_sym' fd argVals arg_llbcs absIds pipeIds
      A_in A_out A_in_dir A_in_nest P_in P_out v_out v_ret_llbc hv_ret
      muts shrs syms symBs inShrs symShrs allShrs shrRets)
    (hS_sym_sb : ∀ b ∈ symBs, S_sym' b.σ = some b.real)
    (hret_pm_in : ∀ r (S_s : SymCtx), (∀ b ∈ symBs, S_s b.σ = some b.real) →
      (llbcMutProjSlotsAt r fd.retTy v_ret_llbc = [] ∨ llbcNestedRetMutProjSlotsAt r fd.retTy v_ret_llbc = []) →
      ∀ hvs, hvs.length = (llbcMutProjSlotsAt r fd.retTy v_ret_llbc ++ llbcNestedRetMutProjSlotsAt r fd.retTy v_ret_llbc).length →
      absProjMutInputs (GF := GF) γt S_s (A_out r).2 hvs ⊢
        concreteProjMut γt r (llbcMutProjSlotsAt r fd.retTy v_ret_llbc ++ llbcNestedRetMutProjSlotsAt r fd.retTy v_ret_llbc) hvs) :
    ∀ r, (a.projMutInDirOf r = [] ∨ a.projMutInNestOf r = []) →
      ∀ hvs, hvs.length = (a.projMutInDirOf r ++ a.projMutInNestOf r).length →
      absProjMutInputs (GF := GF) γt a.S_sym' (a.A_out r).2 hvs ⊢
        concreteProjMut γt r (a.projMutInDirOf r ++ a.projMutInNestOf r) hvs := by
  intro r hm hvs hlen
  subst ha
  dsimp only [mkNested_rsArgs] at hm hlen ⊢
  exact hret_pm_in r S_sym' hS_sym_sb hm hvs hlen

private theorem mkNested_rsIris_ret_ps_in
    {γt : LLBC.ThreadId}
    {L L' : Loan → LLBC.Loan} {S' : ShrCtx} {S_sym_in S_sym' : SymCtx}
    {fd : FunDecl} {argVals : List Val} {arg_llbcs : List LLBC.Val}
    {absIds pipeIds : List AbsId}
    {A_in A_out : RegionVar → List Val × List AbsProj}
    {A_in_dir A_in_nest : RegionVar → List Val}
    {P_in P_out : RegionVar → List AbsProj}
    {v_out : Val} {v_ret_llbc : LLBC.Val} {hv_ret : DataVal}
    {muts : List RetMutLeafN} {shrs : List RetShrLeafN} {syms : List RetSymLeafN} {symBs : List RetSymBLeafN}
    {inShrs : List (RegionVar × Loan × PosFrac × LLBC.Val)}
    {symShrs allShrs shrRets : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val)}
    {a : NestedCallRsArgs}
    (ha : a = mkNested_rsArgs L L' S' S_sym_in S_sym' fd argVals arg_llbcs absIds pipeIds
      A_in A_out A_in_dir A_in_nest P_in P_out v_out v_ret_llbc hv_ret
      muts shrs syms symBs inShrs symShrs allShrs shrRets)
    (hS_sym_sb : ∀ b ∈ symBs, S_sym' b.σ = some b.real)
    (hret_ps_in : ∀ r (S_s : SymCtx), (∀ b ∈ symBs, S_s b.σ = some b.real) →
      absProjShrInputs (GF := GF) γt S_s (A_out r).2 ⊢
        rawShrTokBag (GF := GF) γt (shrTokAt r (symBs.flatMap RetSymBLeafN.shrRets)) ∗
          concreteProjShr γt r (adtShrSlotsAt r fd.retTy v_ret_llbc ++ llbcNestedAdtShrSlotsAt r fd.retTy v_ret_llbc)) :
    ∀ r, absProjShrInputs (GF := GF) γt a.S_sym' (a.A_out r).2 ⊢
      rawShrTokBag (GF := GF) γt (shrTokAt r (a.symBs.flatMap RetSymBLeafN.shrRets)) ∗
        concreteProjShr γt r (a.projShrInDirOf r ++ a.projShrInNestOf r) := by
  intro r
  subst ha
  dsimp only [mkNested_rsArgs]
  exact hret_ps_in r S_sym' hS_sym_sb

def nestedCallRegionsPred (γt : LLBC.ThreadId) (E : CoPset)
    (resBor : LLBC.Loan → LLBC.Val → ShrList → IProp GF)
    (resLoan : LLBC.Loan → LLBC.Val → ShrList → DataVal → IProp GF)
    (remAbs : RegionVar → List DataVal → IProp GF)
    (outerChildEdge : RegionVar → RegionVar → List DataVal → IProp GF)
    (remAbsShr : RegionVar → IProp GF)
    (outerChildEdgeShr : RegionVar → RegionVar → IProp GF)
    (fd : FunDecl) (arg_llbcs : List LLBC.Val) (v_ret_llbc : LLBC.Val)
    (shrRets allShrs : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val))
    (backHVs : List (BackClosure Eff)) : IProp GF :=
  let paramTys := fd.params.map Prod.snd
  let nestedInner := nestedInnerRegionsOf fd.regions paramTys fd.retTy
  let outerOf := outerRegionsOfInnerTys paramTys fd.retTy
  [∗list] entry ∈ pairRegionsWithNestedBacks fd.regions nestedInner backHVs,
    let r := entry.1
    if entry.2.1 then
      match entry.2.2 with
      | [b_pipe, b_main] =>
          let outerParents := ((outerOf r).filter (fun ρ' => fd.regions.contains ρ')).map
            (fun ρ' => (ρ', (fd.outerChildDataTysAt ρ').length))
          iprop(ConcreteAbsInterpPipeG γt E resBor resLoan remAbs outerChildEdge remAbsShr outerChildEdgeShr r
            (llbcNestedPendingLoansListAt r fd.params arg_llbcs)
            outerParents
            (llbcNestedPendingBorrowsAt r fd.retTy v_ret_llbc)
            (fd.remSlotTysFor r).length
            b_pipe (!fd.emitBack && !fd.hasNonStaticMutSignature) ∗
          ConcreteAbsInterpMainNestedG γt E remAbs remAbsShr r
            (llbcLoansAt r fd.retTy v_ret_llbc)
            (llbcMutProjSlotsAt r fd.retTy v_ret_llbc ++
              llbcNestedRetMutProjSlotsAt r fd.retTy v_ret_llbc)
            (adtShrSlotsAt r fd.retTy v_ret_llbc ++
              llbcNestedAdtShrSlotsAt r fd.retTy v_ret_llbc)
            (fd.remSlotTysFor r).length
            (llbcBorrowsOutListAtNested r fd.params arg_llbcs)
            (((fd.params.zip arg_llbcs).flatMap fun q => llbcMutProjSlotsAt r q.1.2 q.2) ++
              ((fd.params.zip arg_llbcs).flatMap fun q => llbcNestedParamMutSlotsAt r q.1.2 q.2))
            ((fd.params.zip arg_llbcs).flatMap fun q => adtShrSlotsAt r q.1.2 q.2 ++
              llbcNestedAdtShrSlotsAt r q.1.2 q.2)
            (shrTokAt r shrRets) (shrTokAt r allShrs)
            b_main (!fd.emitBack && !fd.hasNonStaticMutSignature))
      | _ => iprop(False)
    else
      match entry.2.2 with
      | [b_main] =>
          let waitingInners := nestedInner.filter (fun ρ_in => (outerOf ρ_in).contains r)
          ConcreteAbsInterpOuterNestedG γt E resBor resLoan outerChildEdge outerChildEdgeShr r waitingInners
            (llbcLoansAt r fd.retTy v_ret_llbc)
            (llbcMutProjSlotsAt r fd.retTy v_ret_llbc)
            (adtShrSlotsAt r fd.retTy v_ret_llbc)
            (llbcBorrowsOutListAtNested r fd.params arg_llbcs)
            ((fd.params.zip arg_llbcs).flatMap fun q => llbcMutProjSlotsAt r q.1.2 q.2)
            ((fd.params.zip arg_llbcs).flatMap fun q => adtShrSlotsAt r q.1.2 q.2)
            (shrTokAt r shrRets) (shrTokAt r allShrs)
            (fd.outerChildDataTysAt r).length
            b_main (!fd.emitBack && !fd.hasNonStaticMutSignature)
      | _ => iprop(False)

private theorem mkNested_concPerm
    {γt : LLBC.ThreadId} {E : CoPset}
    {L L' : Loan → LLBC.Loan} {S' : ShrCtx} {S_sym_in S_sym' : SymCtx}
    {fd : FunDecl} {argVals : List Val} {arg_llbcs : List LLBC.Val}
    {absIds pipeIds : List AbsId}
    {A_in A_out : RegionVar → List Val × List AbsProj}
    {A_in_dir A_in_nest : RegionVar → List Val}
    {P_in P_out : RegionVar → List AbsProj}
    {v_out : Val} {v_ret_llbc : LLBC.Val} {hv_ret : DataVal}
    {muts : List RetMutLeafN} {shrs : List RetShrLeafN} {syms : List RetSymLeafN} {symBs : List RetSymBLeafN}
    {inShrs : List (RegionVar × Loan × PosFrac × LLBC.Val)}
    {symShrs allShrs shrRets : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val)}
    {backHVs : List (BackClosure Eff)}
    {resBor : LLBC.Loan → LLBC.Val → ShrList → IProp GF}
    {resLoan : LLBC.Loan → LLBC.Val → ShrList → DataVal → IProp GF}
    {remAbs : RegionVar → List DataVal → IProp GF}
    {outerChildEdge : RegionVar → RegionVar → List DataVal → IProp GF}
    {remAbsShr : RegionVar → IProp GF}
    {outerChildEdgeShr : RegionVar → RegionVar → IProp GF}
    {a : NestedCallRsArgs}
    (ha : a = mkNested_rsArgs L L' S' S_sym_in S_sym' fd argVals arg_llbcs absIds pipeIds
      A_in A_out A_in_dir A_in_nest P_in P_out v_out v_ret_llbc hv_ret
      muts shrs syms symBs inShrs symShrs allShrs shrRets) :
    nestedCallRegionsPred γt E resBor resLoan remAbs outerChildEdge remAbsShr outerChildEdgeShr
      fd arg_llbcs v_ret_llbc shrRets allShrs backHVs ⊢
      ([∗list] entry ∈ pairRegionsWithNestedBacks a.fd.regions a.nestedInner backHVs,
        let r := entry.1
        if entry.2.1 then
          match entry.2.2 with
          | [b_pipe, b_main] =>
              let outerParents := ((a.outerOf r).filter (fun ρ' => a.fd.regions.contains ρ')).map
                (fun ρ' => (ρ', (a.fd.outerChildDataTysAt ρ').length))
              BI.sep
                (ConcreteAbsInterpPipeG γt E resBor resLoan remAbs outerChildEdge remAbsShr outerChildEdgeShr r
                  (llbcNestedPendingLoansListAt r a.fd.params a.arg_llbcs)
                  outerParents
                  (llbcNestedPendingBorrowsAt r a.fd.retTy a.v_ret_llbc)
                  (a.fd.remSlotTysFor r).length
                  b_pipe (!a.fd.emitBack && !a.fd.hasNonStaticMutSignature))
                (ConcreteAbsInterpMainNestedG γt E remAbs remAbsShr r
                  (a.loansInOf r)
                  (a.projMutInDirOf r ++ a.projMutInNestOf r)
                  (a.projShrInDirOf r ++ a.projShrInNestOf r)
                  (a.fd.remSlotTysFor r).length
                  (a.borrowsOutOf r)
                  (a.projMutOutDirOf r ++ a.projMutOutNestOf r)
                  (a.projShrOutDirOf r ++ a.projShrOutNestOf r)
                  (shrTokAt r a.shrRets) (shrTokAt r a.allShrs)
                  b_main (!a.fd.emitBack && !a.fd.hasNonStaticMutSignature))
          | _ => iprop(False)
        else
          match entry.2.2 with
          | [b_main] =>
              let waitingInners := a.nestedInner.filter (fun ρ_in => (a.outerOf ρ_in).contains r)
              ConcreteAbsInterpOuterNestedG γt E resBor resLoan outerChildEdge outerChildEdgeShr r waitingInners
                (a.loansInOf r) (a.projMutInDirOf r) (a.projShrInDirOf r)
                (a.borrowsOutOf r) (a.projMutOutDirOf r) (a.projShrOutDirOf r)
                (shrTokAt r a.shrRets) (shrTokAt r a.allShrs)
                (a.fd.outerChildDataTysAt r).length
                b_main (!a.fd.emitBack && !a.fd.hasNonStaticMutSignature)
          | _ => iprop(False)) := by
  subst ha
  dsimp only [nestedCallRegionsPred, mkNested_rsArgs]
  refine BI.BigSepL.bigSepL_mono fun {_ entry} _ => ?_
  cases h21 : entry.2.1 <;> simp only [↓reduceIte, Bool.false_eq_true]
  · cases entry.2.2 <;> exact .rfl
  · cases h22 : entry.2.2 with
    | nil => exact .rfl
    | cons _ rest =>
      cases rest with
      | nil => exact .rfl
      | cons _ rest2 =>
        cases rest2 with
        | nil =>
          refine BI.sep_mono .rfl (concreteAbsInterpMainNestedG_perm_projShrOut_mk ?_)
          exact flatMap_append_perm_mk
            (fun q : (Var × Ty) × LLBC.Val => adtShrSlotsAt entry.1 q.1.2 q.2)
            (fun q : (Var × Ty) × LLBC.Val => llbcNestedAdtShrSlotsAt entry.1 q.1.2 q.2)
            (fd.params.zip arg_llbcs)
        | cons _ _ => exact .rfl

private theorem mkNested_As_congr
    {fd : FunDecl} {absIds pipeIds : List AbsId}
    {A_in A_out : RegionVar → List Val × List AbsProj}
    {P_in P_out : RegionVar → List AbsProj}
    {pipeChildTys : RegionVar → List DataTy}
    {outerEdgeTys : RegionVar → RegionVar → List DataTy}
    {noPureShr : Bool}
    {As : List RegionAbs}
    (hAs_eq : As = buildNestedAbsList fd.regions
      (nestedInnerRegionsOf fd.regions (fd.params.map Prod.snd) fd.retTy)
      absIds pipeIds (outerRegionsOfInnerTys (fd.params.map Prod.snd) fd.retTy)
      (fun _ => []) (fun r => P_in r ++ P_out r)
      (fun r => (A_in r).1 ++ (A_out r).1) (fun r => (A_in r).2 ++ (A_out r).2)
      pipeChildTys outerEdgeTys noPureShr) :
    let paramTys := fd.params.map Prod.snd
    let nestedInner := nestedInnerRegionsOf fd.regions paramTys fd.retTy
    let outerOf := outerRegionsOfInnerTys paramTys fd.retTy
    As = buildNestedAbsList fd.regions nestedInner absIds pipeIds outerOf
      (fun _ => []) (fun r => P_in r ++ P_out r)
      (fun r => (if r ∈ fd.regions then A_in r else ([], [])).1 ++ (A_out r).1)
      (fun r => (if r ∈ fd.regions then A_in r else ([], [])).2 ++ (A_out r).2)
      pipeChildTys outerEdgeTys noPureShr := by
  intro paramTys nestedInner outerOf
  rw [hAs_eq]
  dsimp only [buildNestedAbsList]
  suffices hgen : ∀ rs : List RegionVar, (∀ r ∈ rs, r ∈ fd.regions) →
      (rs.flatMap fun ρ =>
        let id_m := (lookupRegionAbsId? (absIds.zip fd.regions) ρ).getD 0
        if nestedInner.contains ρ then
          let id_p := (lookupRegionAbsId? (pipeIds.zip nestedInner) ρ).getD 0
          let pipeWaits := (outerOf ρ).filterMap (lookupRegionAbsId? (absIds.zip fd.regions))
          [ RegionAbs.mk id_p [ρ] [] (P_in ρ ++ P_out ρ) pipeWaits [(id_m, pipeChildTys ρ)] noPureShr,
            RegionAbs.mk id_m [ρ] ((A_in ρ).1 ++ (A_out ρ).1) ((A_in ρ).2 ++ (A_out ρ).2) [id_p] [] noPureShr ]
        else
          let outEdges := (nestedInner.filter (fun r_in => (outerOf r_in).contains ρ)).filterMap fun r_in =>
            (lookupRegionAbsId? (pipeIds.zip nestedInner) r_in).map fun id_p => (id_p, outerEdgeTys ρ r_in)
          [ RegionAbs.mk id_m [ρ] ((A_in ρ).1 ++ (A_out ρ).1) ((A_in ρ).2 ++ (A_out ρ).2) [] outEdges noPureShr ]) =
      (rs.flatMap fun ρ =>
        let id_m := (lookupRegionAbsId? (absIds.zip fd.regions) ρ).getD 0
        if nestedInner.contains ρ then
          let id_p := (lookupRegionAbsId? (pipeIds.zip nestedInner) ρ).getD 0
          let pipeWaits := (outerOf ρ).filterMap (lookupRegionAbsId? (absIds.zip fd.regions))
          [ RegionAbs.mk id_p [ρ] [] (P_in ρ ++ P_out ρ) pipeWaits [(id_m, pipeChildTys ρ)] noPureShr,
            RegionAbs.mk id_m [ρ] ((if ρ ∈ fd.regions then A_in ρ else ([], [])).1 ++ (A_out ρ).1)
              ((if ρ ∈ fd.regions then A_in ρ else ([], [])).2 ++ (A_out ρ).2) [id_p] [] noPureShr ]
        else
          let outEdges := (nestedInner.filter (fun r_in => (outerOf r_in).contains ρ)).filterMap fun r_in =>
            (lookupRegionAbsId? (pipeIds.zip nestedInner) r_in).map fun id_p => (id_p, outerEdgeTys ρ r_in)
          [ RegionAbs.mk id_m [ρ] ((if ρ ∈ fd.regions then A_in ρ else ([], [])).1 ++ (A_out ρ).1)
            ((if ρ ∈ fd.regions then A_in ρ else ([], [])).2 ++ (A_out ρ).2) [] outEdges noPureShr ]) from
    hgen fd.regions (fun _ h => h)
  intro rs hrs
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    simp only [List.flatMap_cons]
    have hrr := hrs r List.mem_cons_self
    have ih' := ih fun x hx => hrs x (List.mem_cons_of_mem _ hx)
    simp only [hrr, ↓reduceIte, ih']

private theorem llbcMutProjSlotsAt_no_pair (r : RegionVar) :
    ∀ (τ : Ty) (v_llbc : LLBC.Val) (q : Ty × LLBC.Val),
      q ∈ llbcMutProjSlotsAt r τ v_llbc → ∀ τ₀ τ₁, q.1 ≠ .pair τ₀ τ₁
  | .pair τ₀ τ₁, v_llbc, q, hmem => by
    cases v_llbc with
    | pair v₀ v₁ =>
      simp only [llbcMutProjSlotsAt, List.mem_append] at hmem
      rcases hmem with h0 | h1
      · exact llbcMutProjSlotsAt_no_pair r τ₀ v₀ q h0
      · exact llbcMutProjSlotsAt_no_pair r τ₁ v₁ q h1
    | _ => simp [llbcMutProjSlotsAt] at hmem
  | .sum τ₀ τ₁, _, q, hmem => by
    dsimp only [llbcMutProjSlotsAt] at hmem
    split at hmem
    · simp only [List.mem_singleton] at hmem; subst hmem; intro _ _ h; cases h
    · cases hmem
  | .adt s, _, q, hmem => by
    dsimp only [llbcMutProjSlotsAt] at hmem
    split at hmem
    · simp only [List.mem_singleton] at hmem; subst hmem; intro _ _ h; cases h
    · cases hmem
  | .bool, _, _, hmem | .int, _, _, hmem | .unit, _, _, hmem | .rawPtr _, _, _, hmem
  | .unsafeCell _, _, _, hmem | .ref _ _, _, _, hmem | .refMut _ _, _, _, hmem => by
    simp [llbcMutProjSlotsAt] at hmem

private theorem tyFlattenTargetMatchList_eq_of_no_pair {r : RegionVar} :
    ∀ {τs : List Ty} {ts : List DataTy},
      (∀ τ ∈ τs, ∀ τ₀ τ₁, τ ≠ .pair τ₀ τ₁) →
      TyFlattenTargetMatchList r τs ts →
      ts = τs.map (giveBackDataTy [r])
  | [], _, _, .nil => rfl
  | τ :: τs, _, hno, .cons hm₀ hm₁ => by
    have hτ := hno τ List.mem_cons_self
    cases hm₀ with
    | exact _ =>
      rw [tyFlattenTargetMatchList_eq_of_no_pair (fun x hx => hno x (List.mem_cons_of_mem _ hx)) hm₁]
      rfl
    | pair _ _ _ _ => exact absurd rfl (hτ _ _)
    | pairLeft _ _ _ => exact absurd rfl (hτ _ _)
    | pairRight _ _ _ => exact absurd rfl (hτ _ _)

private theorem mkNested_mainNest_br_core
    {γt : LLBC.ThreadId} {E : CoPset}
    {ctx' : NestedResCtx GF}
    {fracsReqM fracsOutM : FracMap}
    {ρ_abs : SemEnv Eff}
    {remAbs : RegionVar → List DataVal → IProp GF}
    {remAbsShr : RegionVar → IProp GF}
    {noPureShr : Bool} {r : RegionVar} {aid_p aid_m : AbsId}
    {bm : BackClosure Eff}
    {extraOutM extraInM : List (AbsId × (List DataVal → IProp GF))}
    {extraShrOutM extraShrInM : List (AbsId × IProp GF)}
    {a : NestedCallRsArgs}
    (hr : r ∈ a.fd.regions)
    (hr_ni : r ∈ a.nestedInner)
    (hr_ns : r ≠ staticRegion)
    (hpure : ITree.Iris.pureShrM GF Eff = Bool.true → noPureShr = Bool.false → (!a.fd.emitBack && !a.fd.hasNonStaticMutSignature) = Bool.true)
    (hback_bm : ρ_abs.getBack aid_m = some
      (let tgtTys := (RegionAbs.mk aid_m [r] ((a.A_in r).1 ++ (a.A_out r).1)
        ((a.A_in r).2 ++ (a.A_out r).2) [aid_p] [] noPureShr).allOutSlotData.map Prod.snd
       if a.fd.mainOutDataTysAt r == tgtTys then bm else wrapNestedMainBack (a.fd.mainOutDataTysAt r) tgtTys bm))
    (hsrcTys_r : a.fd.mainOutDataTysAt r =
      (a.borrowsOutOf r).map (fun kp => eraseTyData kp.2) ++
      (a.projMutOutDirOf r ++ a.projMutOutNestOf r).map (fun q => giveBackDataTy [r] q.1))
    (hA_in_vals_r : (a.A_in r).1 = a.A_in_dir r ++ a.A_in_nest r)
    (hloans_nn : ∀ p ∈ a.loansInOf r, isNestedMutSlot p.2 = Bool.false)
    (hbor_nn : ∀ kp ∈ a.borrowsOutOf r, isNestedMutSlot kp.2 = Bool.false)
    (hno_mix_in : a.projMutOutDirOf r = [] ∨ a.projMutOutNestConcOf r ++ a.projMutOutNestSymOf r = [])
    (hno_mix_out : a.projMutInDirOf r = [] ∨ a.projMutInNestOf r = [])
    (hslots_split : a.projMutOutNestOf r = a.projMutOutNestConcOf r ++ a.projMutOutNestSymOf r)
    (hfm_conc : TyFlattenTargetMatchList r (a.projMutOutNestConcOf r |>.map Prod.fst)
      (((a.A_in_nest r).flatMap activeBorrowMutTys).map fun p => eraseTyData p.2))
    (hfm_sym : TyFlattenTargetMatchList r ((a.projMutOutDirOf r ++ a.projMutOutNestSymOf r).map Prod.fst)
      (((a.A_in r).2.filterMap AbsProj.projBorrowsSlotData?).map Prod.snd))
    (hnest_slot : ∀ p ∈ (a.A_in_nest r).flatMap activeBorrowMutTys, isNestedMutSlot p.2 = Bool.false)
    (hL_nest_r : ∀ p ∈ (a.A_in_nest r).flatMap activeBorrowMutTys, a.L' p.1 = a.L p.1)
    (hS_sym_old : ∀ σ r_old, a.S_sym σ = some r_old → a.S_sym' σ = some r_old)
    (harg_pm_nest_r : ∀ hvs, hvs.length = (a.projMutOutNestConcOf r).length →
      concreteProjMut (GF := GF) γt r (a.projMutOutNestConcOf r) hvs ⊢
        absMutBorrowOutputsNested (GF := GF) γt a.L ctx'
          ((a.A_in_nest r).flatMap activeBorrowMutTys)
          (flattenDataValsToTys
            ((a.projMutOutNestConcOf r).map fun q => giveBackDataTy [r] q.1)
            (((a.A_in_nest r).flatMap activeBorrowMutTys).map fun p => eraseTyData p.2) hvs))
    (harg_pm_out_r : ∀ hvs, hvs.length = (a.projMutOutDirOf r ++ a.projMutOutNestSymOf r).length →
      concreteProjMut (GF := GF) γt r (a.projMutOutDirOf r ++ a.projMutOutNestSymOf r) hvs ⊢
        absProjMutOutputs (GF := GF) γt a.S_sym (a.A_in r).2
          (flattenDataValsToTys
            ((a.projMutOutDirOf r ++ a.projMutOutNestSymOf r).map fun q => giveBackDataTy [r] q.1)
            (((a.A_in r).2.filterMap AbsProj.projBorrowsSlotData?).map Prod.snd) hvs))
    (harg_ps_out_r : rawShrTokBag (GF := GF) γt (shrTokAt r a.symShrs) ∗
      concreteProjShr γt r (a.projShrOutDirOf r ++ a.projShrOutNestOf r) ⊢
      absProjShrOutputs γt a.S_sym (a.A_in r).2)
    (hchild_main_nil : ctx'.childTys aid_m = [])
    (hno_pl_in_r : ∀ p ∈ (a.A_in r).2, p.isProjLoans = Bool.false ∧ p.isPending = Bool.false)
    (hno_pb_out_r : ∀ p ∈ (a.A_out r).2, p.isProjBorrows = Bool.false ∧ p.isPending = Bool.false)
    (hb : RetOutBundleNested a.fd.retTy a.v_out a.A_out a.P_out a.v_ret_llbc a.hv_ret a.shrRets a.muts a.shrs a.syms a.symBs)
    (hloans_in : a.loansInOf r = (a.muts.filter (fun m => m.ρ == r)).map fun m => (m.ℓ_pl, m.τ))
    (hpm_in_len : ((a.A_out r).2.filterMap AbsProj.projLoansSlotData?).length =
      (a.projMutInDirOf r ++ a.projMutInNestOf r).length)
    (hmut_L : ∀ m ∈ a.muts, a.L' m.ℓ_out = m.ℓ_pl)
    (hshr_L : ∀ e ∈ a.shrs, a.L' e.ℓ_out = e.ℓ_pl)
    (hin_loans_nil_r : ∀ w ∈ a.A_in_dir r ++ a.A_in_nest r, activeLoanMutTys w = [])
    (hout_bms_nil : ∀ v ∈ (a.A_out r).1, activeBorrowMutTys v = [])
    (hbor_fa : List.Forall₂ (fun kp sl => kp.1 = a.L' sl.1 ∧ kp.2 = sl.2)
      (a.borrowsOutOf r) ((a.A_in_dir r).flatMap activeBorrowMutTys))
    (hshrs_perm : (shrTokAt r a.shrRets).Perm
      (shrTokAt r (a.shrs.map fun e => (e.ρ, e.ℓ_pl, e.q, e.u_pl)) ++ shrTokAt r (a.symBs.flatMap RetSymBLeafN.shrRets)))
    (hall_shrs_perm : (shrTokAt r a.allShrs).Perm
      (shrTokAt r (a.inShrs.map fun x => (x.1, a.L' x.2.1, x.2.2)) ++ shrTokAt r a.symShrs))
    (hS_shrs : ∀ e ∈ a.shrs, a.S' e.ℓ_out = some (e.u_pl, e.hv))
    (hS_in : ∀ x ∈ a.inShrs, ∃ hv, a.S' x.2.1 = some (x.2.2.2, hv))
    (hshrs_mem : ∀ e ∈ a.shrs, e.ρ = r →
      (RegionAbs.mk aid_m [r] ((a.A_in r).1 ++ (a.A_out r).1) ((a.A_in r).2 ++ (a.A_out r).2)
        [aid_p] [] noPureShr).containsLoanShr e.ℓ_out = Bool.true)
    (hin_bsr_r : ∀ ℓ, ((a.A_in_dir r ++ a.A_in_nest r).any (Val.containsTopBorrowShrRes ℓ)) = Bool.true ↔
      ∃ x ∈ a.inShrs, x.1 = r ∧ x.2.1 = ℓ)
    (hout_no_bsr : ∀ v ∈ (a.A_out r).1, ∀ ℓ, v.containsTopBorrowShrRes ℓ = Bool.false)
    (hrem_pipe : ∀ v, ctx'.remAbs aid_p aid_m v = remAbs r v)
    (hremShr_pipe : ctx'.remAbsShr aid_p aid_m = remAbsShr r)
    (hcons_main_nil : ctx'.consumers aid_m = [])
    (hret_pm_in_r : (a.projMutInDirOf r = [] ∨ a.projMutInNestOf r = []) →
      ∀ hvs, hvs.length = (a.projMutInDirOf r ++ a.projMutInNestOf r).length →
      absProjMutInputs (GF := GF) γt a.S_sym' (a.A_out r).2 hvs ⊢
        concreteProjMut γt r (a.projMutInDirOf r ++ a.projMutInNestOf r) hvs)
    (hret_ps_in_r : absProjShrInputs (GF := GF) γt a.S_sym' (a.A_out r).2 ⊢
      rawShrTokBag (GF := GF) γt (shrTokAt r (a.symBs.flatMap RetSymBLeafN.shrRets)) ∗
        concreteProjShr γt r (a.projShrInDirOf r ++ a.projShrInNestOf r))
    (hrem_len : (ctx'.edgeChildTys aid_p aid_m).length = (a.fd.remSlotTysFor r).length)
    (hreq_main : fracsReqM = shrFoldNested ((a.shrs.filter (fun e => e.ρ == r)).map fun e => (e.ρ, e.ℓ_out, e.q, e.u_pl)))
    (hout_main : fracsOutM = shrFoldNested (a.inShrs.filter (fun x => x.1 == r)))
    (hedges_out : extraOutM = []) (hedges_in : extraInM = [])
    (hedges_shr_out : extraShrOutM = []) (hedges_shr_in : extraShrInM = [])
    (hno_triples : ∀ w ∈ (a.A_in r).1 ++ (a.A_out r).1, ∀ ℓs p ℓ, ¬ valShrTriples w ℓs p ℓ) :
    let A_m : RegionAbs := ⟨aid_m, [r], (a.A_in r).1 ++ (a.A_out r).1,
      (a.A_in r).2 ++ (a.A_out r).2, [aid_p], [], noPureShr⟩
    ConcreteAbsInterpMainNestedG γt E remAbs remAbsShr r
      (a.loansInOf r) (a.projMutInDirOf r ++ a.projMutInNestOf r) (a.projShrInDirOf r ++ a.projShrInNestOf r)
      (a.fd.remSlotTysFor r).length (a.borrowsOutOf r) (a.projMutOutDirOf r ++ a.projMutOutNestOf r)
      (a.projShrOutDirOf r ++ a.projShrOutNestOf r) (shrTokAt r a.shrRets) (shrTokAt r a.allShrs)
      bm (!a.fd.emitBack && !a.fd.hasNonStaticMutSignature) ⊢
      OwnAbsEntryNested γt E a.L' a.S' a.S_sym' ρ_abs ctx' fracsReqM fracsOutM A_m
        extraOutM extraInM extraShrOutM extraShrInM := by
  have _ := hr; have _ := hr_ni
  have hpm_nest_lift : ∀ hvs, hvs.length = (a.projMutOutNestConcOf r).length →
      concreteProjMut (GF := GF) γt r (a.projMutOutNestConcOf r) hvs ⊢
        absMutBorrowOutputsNested (GF := GF) γt a.L' ctx'
          ((a.A_in_nest r).flatMap activeBorrowMutTys)
          (flattenDataValsToTys
            ((a.projMutOutNestConcOf r).map fun q => giveBackDataTy [r] q.1)
            (((a.A_in_nest r).flatMap activeBorrowMutTys).map fun p => eraseTyData p.2) hvs) := fun hvs hlen => by
    refine (harg_pm_nest_r hvs hlen).trans (absMutBorrowOutputsNested_congr_L _ _ fun p hp => ?_)
    exact ⟨hnest_slot p hp, hL_nest_r p hp⟩
  have hpm_out_lift : ∀ hvs, hvs.length = (a.projMutOutDirOf r ++ a.projMutOutNestSymOf r).length →
      concreteProjMut (GF := GF) γt r (a.projMutOutDirOf r ++ a.projMutOutNestSymOf r) hvs ⊢
        absProjMutOutputs (GF := GF) γt a.S_sym' (a.A_in r).2
          (flattenDataValsToTys
            ((a.projMutOutDirOf r ++ a.projMutOutNestSymOf r).map fun q => giveBackDataTy [r] q.1)
            (((a.A_in r).2.filterMap AbsProj.projBorrowsSlotData?).map Prod.snd) hvs) := fun hvs hlen =>
    (harg_pm_out_r hvs hlen).trans (absProjMutOutputs_mono_symCtx hS_sym_old (a.A_in r).2 _)
  have hps_out_lift : rawShrTokBag (GF := GF) γt (shrTokAt r a.symShrs) ∗
      concreteProjShr (GF := GF) γt r (a.projShrOutDirOf r ++ a.projShrOutNestOf r) ⊢
      absProjShrOutputs (GF := GF) γt a.S_sym' (a.A_in r).2 :=
    harg_ps_out_r.trans (absProjShrOutputs_mono_symCtx hS_sym_old (a.A_in r).2)
  let A_m : RegionAbs := ⟨aid_m, [r], (a.A_in r).1 ++ (a.A_out r).1,
    (a.A_in r).2 ++ (a.A_out r).2, [aid_p], [], noPureShr⟩
  subst hreq_main hout_main hedges_out hedges_in hedges_shr_out hedges_shr_in
  rw [← hrem_len]
  have hmn_ent := concreteAbsInterpMainNestedG_wrap_to_ownAbsEntry (GF := GF) (M := E)
    (ps_dir := a.A_in_dir r) (ps_nest := a.A_in_nest r)
    (a_out_vals := (a.A_out r).1) (projs_in := (a.A_in r).2) (projs_out := (a.A_out r).2)
    (loansIn := a.loansInOf r) (projMutIn := a.projMutInDirOf r ++ a.projMutInNestOf r)
    (borrowsOut := a.borrowsOutOf r) (projMutOut := a.projMutOutDirOf r ++ a.projMutOutNestOf r)
    (projMutOut_dir := a.projMutOutDirOf r) (projMutOut_nestConc := a.projMutOutNestConcOf r)
    (projMutOut_nestSym := a.projMutOutNestSymOf r)
    (shrRets_l := a.shrRets) (shrArgs_l := a.allShrs)
    (muts := a.muts) (shrs := a.shrs) (symBs := a.symBs) (inShrs := a.inShrs) (symShrs := a.symShrs)
    ⟨by dsimp only [A_m]; rw [hA_in_vals_r], rfl, rfl, hpure, hback_bm, hsrcTys_r, hchild_main_nil,
      hno_pl_in_r, hno_pb_out_r, hpm_in_len⟩
    ⟨hloans_in, hloans_nn, hb.mut_out r, hmut_L, hin_loans_nil_r, hout_bms_nil, hbor_fa, hbor_nn,
      congrArg (a.projMutOutDirOf r ++ ·) hslots_split, hno_mix_in, hfm_conc, hfm_sym⟩
    ⟨hshr_L, hshrs_perm, hall_shrs_perm, fun e he _ => ⟨e.hv, hS_shrs e he⟩,
      fun x hx _ => hS_in x hx, fun e he hρ => hshrs_mem e he hρ, hin_bsr_r, hout_no_bsr⟩
    ⟨hrem_pipe, hremShr_pipe, hcons_main_nil, hpm_nest_lift, fun hvs hlen => hret_pm_in_r hno_mix_out hvs hlen,
      hpm_out_lift, hret_ps_in_r, hps_out_lift⟩
    (isStatic_false_of_regions_singleton_ne_call rfl hr_ns)
  have htri : (emp : IProp GF) ⊢ TriplesAddrAgree a.L' a.S' (NestedShrTriple A_m.vals) :=
    triplesAddrAgree_empty_of_no_triples (GF := GF) (L' := a.L') (S' := a.S') hno_triples
  exact BI.entails_trans BI.emp_sep.2 (BI.entails_trans (BI.sep_mono htri BI.entails_refl) hmn_ent)

private theorem mkNested_mainOut_br_core
    {γt : LLBC.ThreadId} {E : CoPset}
    {ctx' : NestedResCtx GF}
    {fracsReqM fracsOutM : FracMap}
    {ρ_abs : SemEnv Eff}
    {outerChildEdge : RegionVar → RegionVar → List DataVal → IProp GF}
    {outerChildEdgeShr : RegionVar → RegionVar → IProp GF}
    {outerEdgeTys : RegionVar → RegionVar → List DataTy}
    {noPureShr : Bool} {r : RegionVar} {aid_m : AbsId}
    {bm : BackClosure Eff}
    {extraOutM extraInM : List (AbsId × (List DataVal → IProp GF))}
    {extraShrOutM extraShrInM : List (AbsId × IProp GF)}
    {a : NestedCallRsArgs}
    (hr : r ∈ a.fd.regions)
    (hr_ns : r ≠ staticRegion)
    (hpure : ITree.Iris.pureShrM GF Eff = Bool.true → noPureShr = Bool.false → (!a.fd.emitBack && !a.fd.hasNonStaticMutSignature) = Bool.true)
    (hback_bm : ρ_abs.getBack aid_m = some bm)
    (hA_in_vals_r : (a.A_in r).1 = a.A_in_dir r ++ a.A_in_nest r)
    (hno_pl_in_r : ∀ p ∈ (a.A_in r).2, p.isProjLoans = Bool.false ∧ p.isPending = Bool.false)
    (hno_pb_out_r : ∀ p ∈ (a.A_out r).2, p.isProjBorrows = Bool.false ∧ p.isPending = Bool.false)
    (hout_prep_r : (a.A_in_nest r).flatMap activeBorrowMutTys = [] ∧
      a.projMutOutNestSymOf r = [] ∧ a.projMutInNestOf r = [] ∧
      a.projShrInNestOf r = [] ∧ a.projShrOutNestOf r = [])
    (h_no_pair : ∀ τ ∈ (a.projMutOutDirOf r ++ a.projMutOutNestSymOf r).map Prod.fst,
      ∀ τ₀ τ₁, τ ≠ .pair τ₀ τ₁)
    (hfm_sym : TyFlattenTargetMatchList r ((a.projMutOutDirOf r ++ a.projMutOutNestSymOf r).map Prod.fst)
      (((a.A_in r).2.filterMap AbsProj.projBorrowsSlotData?).map Prod.snd))
    (hb : RetOutBundleNested a.fd.retTy a.v_out a.A_out a.P_out a.v_ret_llbc a.hv_ret a.shrRets a.muts a.shrs a.syms a.symBs)
    (hloans_in : a.loansInOf r = (a.muts.filter (fun m => m.ρ == r)).map fun m => (m.ℓ_pl, m.τ))
    (hpm_in_len : ((a.A_out r).2.filterMap AbsProj.projLoansSlotData?).length =
      (a.projMutInDirOf r ++ a.projMutInNestOf r).length)
    (hmut_L : ∀ m ∈ a.muts, a.L' m.ℓ_out = m.ℓ_pl)
    (hctx_resLoan : ∀ m ∈ a.muts, ctx'.resLoan m.ℓ_out = resLoan m.ℓ_pl)
    (hshr_L : ∀ e ∈ a.shrs, a.L' e.ℓ_out = e.ℓ_pl)
    (hin_loans_nil_r : ∀ w ∈ a.A_in_dir r ++ a.A_in_nest r, activeLoanMutTys w = [])
    (hout_bms_nil : ∀ v ∈ (a.A_out r).1, activeBorrowMutTys v = [])
    (hbor_fa : List.Forall₂ (fun kp sl => kp.1 = a.L' sl.1 ∧ kp.2 = sl.2)
      (a.borrowsOutOf r) ((a.A_in_dir r).flatMap activeBorrowMutTys))
    (hctx_resBor_dir_r : ∀ p ∈ (a.A_in_dir r).flatMap activeBorrowMutTys,
      isNestedMutSlot p.2 = Bool.true → ctx'.resBor p.1 = resBor (a.L' p.1))
    (hret_pm_in_r : (a.projMutInDirOf r = [] ∨ a.projMutInNestOf r = []) →
      ∀ hvs, hvs.length = (a.projMutInDirOf r ++ a.projMutInNestOf r).length →
      absProjMutInputs (GF := GF) γt a.S_sym' (a.A_out r).2 hvs ⊢
        concreteProjMut γt r (a.projMutInDirOf r ++ a.projMutInNestOf r) hvs)
    (harg_pm_out_r : ∀ hvs, hvs.length = (a.projMutOutDirOf r ++ a.projMutOutNestSymOf r).length →
      concreteProjMut (GF := GF) γt r (a.projMutOutDirOf r ++ a.projMutOutNestSymOf r) hvs ⊢
        absProjMutOutputs (GF := GF) γt a.S_sym (a.A_in r).2
          (flattenDataValsToTys
            ((a.projMutOutDirOf r ++ a.projMutOutNestSymOf r).map fun q => giveBackDataTy [r] q.1)
            (((a.A_in r).2.filterMap AbsProj.projBorrowsSlotData?).map Prod.snd) hvs))
    (hret_ps_in_r : absProjShrInputs (GF := GF) γt a.S_sym' (a.A_out r).2 ⊢
      rawShrTokBag (GF := GF) γt (shrTokAt r (a.symBs.flatMap RetSymBLeafN.shrRets)) ∗
        concreteProjShr γt r (a.projShrInDirOf r ++ a.projShrInNestOf r))
    (harg_ps_out_r : rawShrTokBag (GF := GF) γt (shrTokAt r a.symShrs) ∗
      concreteProjShr γt r (a.projShrOutDirOf r ++ a.projShrOutNestOf r) ⊢
      absProjShrOutputs γt a.S_sym (a.A_in r).2)
    (hS_sym_old : ∀ σ r_old, a.S_sym σ = some r_old → a.S_sym' σ = some r_old)
    (hctx_rem_main_r : ∀ cid v, ctx'.remAbs aid_m cid v = iprop(emp))
    (hctx_remShr_outer_r : ∀ ρ_in ∈ a.nestedInner.filter (fun ρ_in => (a.outerOf ρ_in).contains r),
      ctx'.remAbsShr aid_m (lookupRegionAbsId? (a.pipeIds.zip a.nestedInner) ρ_in |>.getD 0) = outerChildEdgeShr r ρ_in)
    (hctx_cons_outer_r : ctx'.consumers aid_m =
      (a.nestedInner.filter (fun ρ_in => (a.outerOf ρ_in).contains r)).map
        fun ρ_in => lookupRegionAbsId? (a.pipeIds.zip a.nestedInner) ρ_in |>.getD 0)
    (hctx_edge_main_r : ∀ ρ_in ∈ a.nestedInner.filter (fun ρ_in => (a.outerOf ρ_in).contains r),
      ctx'.edgeChildTys aid_m (lookupRegionAbsId? (a.pipeIds.zip a.nestedInner) ρ_in |>.getD 0) = ctx'.childTys aid_m)
    (hchild_len : (ctx'.childTys aid_m).length = (a.fd.outerChildDataTysAt r).length)
    (hreq_main : fracsReqM = shrFoldNested ((a.shrs.filter (fun e => e.ρ == r)).map fun e => (e.ρ, e.ℓ_out, e.q, e.u_pl)))
    (hout_main : fracsOutM = shrFoldNested (a.inShrs.filter (fun x => x.1 == r)))
    (hedges_out : extraOutM = (a.nestedInner.filter (fun ρ_in => (a.outerOf ρ_in).contains r)).map fun ρ_in =>
      (lookupRegionAbsId? (a.pipeIds.zip a.nestedInner) ρ_in |>.getD 0, outerChildEdge r ρ_in))
    (hedges_in : extraInM = [])
    (hedges_shr_emp : ∀ p ∈ extraShrOutM, p.2 = iprop(emp))
    (hshrs_perm : (shrTokAt r a.shrRets).Perm
      (shrTokAt r (a.shrs.map fun e => (e.ρ, e.ℓ_pl, e.q, e.u_pl)) ++ shrTokAt r (a.symBs.flatMap RetSymBLeafN.shrRets)))
    (hall_shrs_perm : (shrTokAt r a.allShrs).Perm
      (shrTokAt r (a.inShrs.map fun x => (x.1, a.L' x.2.1, x.2.2)) ++ shrTokAt r a.symShrs))
    (hS_shrs : ∀ e ∈ a.shrs, a.S' e.ℓ_out = some (e.u_pl, e.hv))
    (hS_in : ∀ x ∈ a.inShrs, ∃ hv, a.S' x.2.1 = some (x.2.2.2, hv))
    (hshrs_mem : ∀ e ∈ a.shrs, e.ρ = r →
      (RegionAbs.mk aid_m [r] ((a.A_in r).1 ++ (a.A_out r).1) ((a.A_in r).2 ++ (a.A_out r).2)
        [] ((a.nestedInner.filter (fun r_in => (a.outerOf r_in).contains r)).filterMap fun r_in =>
          (lookupRegionAbsId? (a.pipeIds.zip a.nestedInner) r_in).map fun id_p => (id_p, outerEdgeTys r r_in)) noPureShr).containsLoanShr e.ℓ_out = Bool.true)
    (hin_bsr_r : ∀ ℓ, ((a.A_in_dir r ++ a.A_in_nest r).any (Val.containsTopBorrowShrRes ℓ)) = Bool.true ↔
      ∃ x ∈ a.inShrs, x.1 = r ∧ x.2.1 = ℓ)
    (hout_no_bsr : ∀ v ∈ (a.A_out r).1, ∀ ℓ, v.containsTopBorrowShrRes ℓ = Bool.false)
    (hno_triples : ∀ w ∈ (a.A_in r).1 ++ (a.A_out r).1, ∀ ℓs p ℓ, ¬ valShrTriples w ℓs p ℓ) :
    let outEdges := (a.nestedInner.filter (fun r_in => (a.outerOf r_in).contains r)).filterMap fun r_in =>
      (lookupRegionAbsId? (a.pipeIds.zip a.nestedInner) r_in).map fun id_p => (id_p, outerEdgeTys r r_in)
    let A_m : RegionAbs := ⟨aid_m, [r], (a.A_in r).1 ++ (a.A_out r).1, (a.A_in r).2 ++ (a.A_out r).2, [], outEdges, noPureShr⟩
    let waitingInners := a.nestedInner.filter (fun ρ_in => (a.outerOf ρ_in).contains r)
    ConcreteAbsInterpOuterNestedG γt E resBor resLoan outerChildEdge outerChildEdgeShr r waitingInners
      (a.loansInOf r) (a.projMutInDirOf r) (a.projShrInDirOf r)
      (a.borrowsOutOf r) (a.projMutOutDirOf r) (a.projShrOutDirOf r)
      (shrTokAt r a.shrRets) (shrTokAt r a.allShrs)
      (a.fd.outerChildDataTysAt r).length
      bm (!a.fd.emitBack && !a.fd.hasNonStaticMutSignature) ⊢
      OwnAbsEntryNested γt E a.L' a.S' a.S_sym' ρ_abs ctx' fracsReqM fracsOutM A_m
        extraOutM extraInM extraShrOutM extraShrInM := by
  have _ := hr
  obtain ⟨hnest_nil, hpm_sym_zero, hret_nest_mut_nil, hret_nest_adt_nil, hparam_nest_adt_nil⟩ := hout_prep_r
  have h_tys_eq := tyFlattenTargetMatchList_eq_of_no_pair h_no_pair hfm_sym
  have hpm_out_len_orig : ((a.A_in r).2.filterMap AbsProj.projBorrowsSlotData?).length =
      (a.projMutOutDirOf r ++ a.projMutOutNestSymOf r).length := by
    have hl := congrArg List.length h_tys_eq
    simpa only [List.length_map] using hl
  have harg_pm_out_orig : ∀ hvs, hvs.length = (a.projMutOutDirOf r ++ a.projMutOutNestSymOf r).length →
      concreteProjMut (GF := GF) γt r (a.projMutOutDirOf r ++ a.projMutOutNestSymOf r) hvs ⊢
        absProjMutOutputs (GF := GF) γt a.S_sym (a.A_in r).2 hvs := by
    intro hvs hlen
    have hres := harg_pm_out_r hvs hlen
    simp only [List.map_map, Function.comp_def] at h_tys_eq
    rw [← h_tys_eq, flattenDataValsToTys_self _ hvs (by simpa only [List.length_map] using hpm_out_len_orig ▸ hlen)] at hres
    exact hres
  exact to_ownAbsList_mainOut_br hA_in_vals_r hpure hback_bm hno_pl_in_r
    hno_pb_out_r hnest_nil hpm_sym_zero hret_nest_mut_nil hret_nest_adt_nil hparam_nest_adt_nil
    hloans_in (hb.mut_out r) hmut_L hctx_resLoan hshr_L
    hin_loans_nil_r hout_bms_nil hbor_fa hctx_resBor_dir_r
    hpm_out_len_orig hpm_in_len hret_pm_in_r harg_pm_out_orig
    hret_ps_in_r harg_ps_out_r hS_sym_old hctx_rem_main_r
    hctx_remShr_outer_r hctx_cons_outer_r hctx_edge_main_r hchild_len
    hreq_main hout_main hedges_out hedges_in hedges_shr_emp
    hshrs_perm hall_shrs_perm hS_shrs hS_in
    (fun e he hρ => by have h := hshrs_mem e he hρ; simp [RegionAbs.containsLoanShr] at h ⊢; exact h)
    hin_bsr_r hout_no_bsr hno_triples hr_ns

private def nestedPipeEntry
    (γt : LLBC.ThreadId) (E : CoPset)
    (resBor : LLBC.Loan → LLBC.Val → ShrList → IProp GF)
    (resLoan : LLBC.Loan → LLBC.Val → ShrList → DataVal → IProp GF)
    (remAbs : RegionVar → List DataVal → IProp GF)
    (outerChildEdge : RegionVar → RegionVar → List DataVal → IProp GF)
    (remAbsShr : RegionVar → IProp GF)
    (outerChildEdgeShr : RegionVar → RegionVar → IProp GF)
    (a : NestedCallRsArgs) (r : RegionVar) (b_pipe : BackClosure Eff) : IProp GF :=
  let outerParents := ((a.outerOf r).filter (fun ρ' => a.fd.regions.contains ρ')).map
    (fun ρ' => (ρ', (a.fd.outerChildDataTysAt ρ').length))
  ConcreteAbsInterpPipeG γt E resBor resLoan remAbs outerChildEdge remAbsShr outerChildEdgeShr r
    (llbcNestedPendingLoansListAt r a.fd.params a.arg_llbcs)
    outerParents
    (llbcNestedPendingBorrowsAt r a.fd.retTy a.v_ret_llbc)
    (a.fd.remSlotTysFor r).length
    b_pipe (!a.fd.emitBack && !a.fd.hasNonStaticMutSignature)

private def nestedMainNestEntry
    (γt : LLBC.ThreadId) (E : CoPset)
    (remAbs : RegionVar → List DataVal → IProp GF)
    (remAbsShr : RegionVar → IProp GF)
    (a : NestedCallRsArgs) (r : RegionVar) (b_main : BackClosure Eff) : IProp GF :=
  ConcreteAbsInterpMainNestedG γt E remAbs remAbsShr r
    (a.loansInOf r)
    (a.projMutInDirOf r ++ a.projMutInNestOf r)
    (a.projShrInDirOf r ++ a.projShrInNestOf r)
    (a.fd.remSlotTysFor r).length
    (a.borrowsOutOf r)
    (a.projMutOutDirOf r ++ a.projMutOutNestOf r)
    (a.projShrOutDirOf r ++ a.projShrOutNestOf r)
    (shrTokAt r a.shrRets) (shrTokAt r a.allShrs)
    b_main (!a.fd.emitBack && !a.fd.hasNonStaticMutSignature)

private def nestedMainOutEntry
    (γt : LLBC.ThreadId) (E : CoPset)
    (resBor : LLBC.Loan → LLBC.Val → ShrList → IProp GF)
    (resLoan : LLBC.Loan → LLBC.Val → ShrList → DataVal → IProp GF)
    (outerChildEdge : RegionVar → RegionVar → List DataVal → IProp GF)
    (outerChildEdgeShr : RegionVar → RegionVar → IProp GF)
    (a : NestedCallRsArgs) (r : RegionVar) (b_main : BackClosure Eff) : IProp GF :=
  let waitingInners := a.nestedInner.filter (fun ρ_in => (a.outerOf ρ_in).contains r)
  ConcreteAbsInterpOuterNestedG γt E resBor resLoan outerChildEdge outerChildEdgeShr r waitingInners
    (a.loansInOf r) (a.projMutInDirOf r) (a.projShrInDirOf r)
    (a.borrowsOutOf r) (a.projMutOutDirOf r) (a.projShrOutDirOf r)
    (shrTokAt r a.shrRets) (shrTokAt r a.allShrs)
    (a.fd.outerChildDataTysAt r).length
    b_main (!a.fd.emitBack && !a.fd.hasNonStaticMutSignature)

private theorem mkNested_pipe_br_aux
    {γt : LLBC.ThreadId} {E : CoPset}
    {ctx' : NestedResCtx GF}
    {fracsReq' fracsOut' : AbsId → FracMap}
    {backHVs : List (BackClosure Eff)} {ρ_abs : SemEnv Eff}
    {resBor : LLBC.Loan → LLBC.Val → ShrList → IProp GF}
    {resLoan : LLBC.Loan → LLBC.Val → ShrList → DataVal → IProp GF}
    {remAbs : RegionVar → List DataVal → IProp GF}
    {outerChildEdge : RegionVar → RegionVar → List DataVal → IProp GF}
    {remAbsShr : RegionVar → IProp GF}
    {outerChildEdgeShr : RegionVar → RegionVar → IProp GF}
    {pipeChildTys : RegionVar → List DataTy}
    {noPureShr : Bool}
    {a : NestedCallRsArgs}
    (hne : a.nestedInner = nestedInnerRegionsOf a.fd.regions (a.fd.params.map Prod.snd) a.fd.retTy)
    (hoe : a.outerOf = outerRegionsOfInnerTys (a.fd.params.map Prod.snd) a.fd.retTy)
    (hndR : a.fd.regions.Nodup)
    (hlenA : a.absIds.length = a.fd.regions.length)
    (hws2 : wellShapedNested2Sig a.fd.regions (a.fd.params.map Prod.snd) a.fd.retTy = Bool.true)
    (hret_child : retNestedChildMatchesErase a.fd.regions (a.fd.params.map Prod.snd) a.fd.retTy = Bool.true)
    (hret_regs : ∀ ρ ∈ a.fd.retTy.nonStaticRegions, ρ ∈ a.fd.regions)
    (hnoStaticReg : a.fd.regions.contains staticRegion = Bool.false)
    (hinjM : ∀ r₁ ∈ a.fd.regions, ∀ r₂ ∈ a.fd.regions,
      (lookupRegionAbsId? (a.absIds.zip a.fd.regions) r₁ |>.getD 0) =
      (lookupRegionAbsId? (a.absIds.zip a.fd.regions) r₂ |>.getD 0) → r₁ = r₂)
    (houter_ok : ∀ r ∈ a.nestedInner, ∀ ρ' ∈ a.outerOf r, ρ' ∈ a.fd.regions ∧ !a.nestedInner.contains ρ' = Bool.true)
    (hL_pipe_in : ∀ r ∈ a.nestedInner,
      ∀ p ∈ a.P_in r, ∀ ℓ τ, p = .pendingProjLoans ℓ τ [r] → a.L' ℓ = a.L ℓ)
    (hargs_slots_mk : ∀ r ∈ a.fd.regions,
      ((a.fd.params.zip a.arg_llbcs).flatMap fun q => llbcNestedPendingLoansAt r q.1.2 q.2) =
        (a.P_in r).filterMap (fun p => match p with | .pendingProjLoans ℓ τ_in _ => some (a.L ℓ, τ_in) | _ => none) ∧
      (∀ p ∈ a.P_in r, ∃ ℓ τ_in, p = .pendingProjLoans ℓ τ_in [r]))
    (hb : RetOutBundleNested a.fd.retTy a.v_out a.A_out a.P_out a.v_ret_llbc a.hv_ret a.shrRets a.muts a.shrs a.syms a.symBs)
    (hmut_reg : ∀ m ∈ a.muts, m.ρ ∈ a.fd.retTy.allRegions)
    (hmut_noself : ∀ m ∈ a.muts, isNestedMutSlot m.τ = Bool.true → m.τ.containsRegion m.ρ = Bool.false)
    (hmut_gb : ∀ r' ∈ a.nestedInner, ∀ m ∈ a.muts, isNestedMutSlot m.τ = Bool.true →
      m.τ.containsRegion r' = Bool.true → giveBackDataTy? [r'] m.τ = some (eraseTyData m.τ))
    (hpure : LeanDev.ITree.Iris.pureShrM GF Eff = Bool.true → noPureShr = Bool.false → (!a.fd.emitBack && !a.fd.hasNonStaticMutSignature) = Bool.true)
    (hback :
      ∀ entry ∈ pairRegionsWithNestedBacks a.fd.regions a.nestedInner backHVs,
        let aid_m := lookupRegionAbsId? (a.absIds.zip a.fd.regions) entry.1 |>.getD 0
        let aid_p := lookupRegionAbsId? (a.pipeIds.zip a.nestedInner) entry.1 |>.getD 0
        if entry.2.1 then
          match entry.2.2 with
          | [bp, bm] =>
            let A_m : RegionAbs := ⟨aid_m, [entry.1], (a.A_in entry.1).1 ++ (a.A_out entry.1).1,
              (a.A_in entry.1).2 ++ (a.A_out entry.1).2, [aid_p], [], noPureShr⟩
            let srcTys := a.fd.mainOutDataTysAt entry.1
            let tgtTys := A_m.allOutSlotData.map Prod.snd
            ρ_abs.getBack aid_p = some bp ∧
            ρ_abs.getBack aid_m = some
              (if srcTys == tgtTys then bm else wrapNestedMainBack srcTys tgtTys bm)
          | _ => False
        else
          match entry.2.2 with
          | [bm] => ρ_abs.getBack aid_m = some bm
          | _ => False)
    (hctx_resBor_pipe : ∀ r ∈ a.nestedInner,
      ∀ p ∈ a.P_in r, ∀ ℓ τ, p = .pendingProjLoans ℓ τ [r] → ctx'.resBor ℓ = resBor (a.L' ℓ))
    (hctx_resLoan : ∀ m ∈ a.muts, ctx'.resLoan m.ℓ_out = resLoan m.ℓ_pl)
    (hctx_cons_pipe : ∀ r ∈ a.nestedInner,
      ctx'.consumers (lookupRegionAbsId? (a.pipeIds.zip a.nestedInner) r |>.getD 0) =
        [lookupRegionAbsId? (a.absIds.zip a.fd.regions) r |>.getD 0])
    (hctx_rem_pipe : ∀ r ∈ a.nestedInner,
      ∀ v, ctx'.remAbs (lookupRegionAbsId? (a.pipeIds.zip a.nestedInner) r |>.getD 0)
        (lookupRegionAbsId? (a.absIds.zip a.fd.regions) r |>.getD 0) v = remAbs r v)
    (hctx_remShr_pipe : ∀ r ∈ a.nestedInner,
      ctx'.remAbsShr (lookupRegionAbsId? (a.pipeIds.zip a.nestedInner) r |>.getD 0)
        (lookupRegionAbsId? (a.absIds.zip a.fd.regions) r |>.getD 0) = remAbsShr r)
    (hctx_remShr_outer : ∀ ρ' ∈ a.fd.regions, ¬ a.nestedInner.contains ρ' = Bool.true →
      ∀ ρ_in ∈ a.nestedInner, (a.outerOf ρ_in).contains ρ' = Bool.true →
        ctx'.remAbsShr (lookupRegionAbsId? (a.absIds.zip a.fd.regions) ρ' |>.getD 0)
          (lookupRegionAbsId? (a.pipeIds.zip a.nestedInner) ρ_in |>.getD 0) =
          outerChildEdgeShr ρ' ρ_in)
    (hctx_edge_outer : ∀ ρ' ∈ a.fd.regions, ¬ a.nestedInner.contains ρ' = Bool.true →
      ∀ ρ_in ∈ a.nestedInner, (a.outerOf ρ_in).contains ρ' = Bool.true →
        ctx'.edgeChildTys (lookupRegionAbsId? (a.absIds.zip a.fd.regions) ρ' |>.getD 0)
          (lookupRegionAbsId? (a.pipeIds.zip a.nestedInner) ρ_in |>.getD 0) =
          a.fd.outerEdgeDataTysAt ρ' ρ_in)
    (hctx_child_pipe : ∀ r ∈ a.nestedInner,
      ctx'.childTys (lookupRegionAbsId? (a.pipeIds.zip a.nestedInner) r |>.getD 0) = a.fd.remSlotTysFor r)
    (hctx_slot : ∀ r ∈ a.nestedInner,
      ∀ idx (hi : idx < (a.muts.filter (fun m => isNestedMutSlot m.τ && m.τ.containsRegion r)).length),
        let m := (a.muts.filter (fun m => isNestedMutSlot m.τ && m.τ.containsRegion r))[idx]
        ctx'.loanChildSlot? m.ℓ_out =
          some (SlotKey.childOut (lookupRegionAbsId? (a.absIds.zip a.fd.regions) m.ρ |>.getD 0)
            (lookupRegionAbsId? (a.pipeIds.zip a.nestedInner) r |>.getD 0) idx))
    (hreq_pipe : ∀ r ∈ a.nestedInner,
      fracsReq' (lookupRegionAbsId? (a.pipeIds.zip a.nestedInner) r |>.getD 0) = FracMap.empty)
    (hout_pipe : ∀ r ∈ a.nestedInner,
      fracsOut' (lookupRegionAbsId? (a.pipeIds.zip a.nestedInner) r |>.getD 0) = FracMap.empty)
    {newEdges : List (HandoffEdge GF)}
    (hedges_p : ∀ r ∈ a.nestedInner,
      let aid_p := (lookupRegionAbsId? (a.pipeIds.zip a.nestedInner) r).getD 0
      edgesExtraOuts newEdges aid_p = [] ∧
      (edgesExtraIns newEdges aid_p).Perm
        (((a.outerOf r).filter (fun ρ' => a.fd.regions.contains ρ')).map
          fun ρ' => ((lookupRegionAbsId? (a.absIds.zip a.fd.regions) ρ').getD 0, outerChildEdge ρ' r)))
    (hedges_shr_emp : ∀ aid p, p ∈ edgesExtraShrOuts newEdges aid → p.2 = iprop(emp)) :
    ∀ r ∈ a.fd.regions, a.nestedInner.contains r = Bool.true → ∀ bp bm,
      (r, Bool.true, [bp, bm]) ∈ pairRegionsWithNestedBacks a.fd.regions a.nestedInner backHVs →
      let aid_p := (lookupRegionAbsId? (a.pipeIds.zip a.nestedInner) r).getD 0
      let aid_m := (lookupRegionAbsId? (a.absIds.zip a.fd.regions) r).getD 0
      let waits := (a.outerOf r).filterMap (lookupRegionAbsId? (a.absIds.zip a.fd.regions))
      let A_p : RegionAbs := ⟨aid_p, [r], [], a.P_in r ++ a.P_out r, waits, [(aid_m, pipeChildTys r)], noPureShr⟩
      nestedPipeEntry γt E resBor resLoan remAbs outerChildEdge remAbsShr outerChildEdgeShr a r bp ⊢
        OwnAbsEntryNested γt E a.L' a.S' a.S_sym' ρ_abs ctx'
          (fracsReq' aid_p) (fracsOut' aid_p) A_p
          (edgesExtraOuts newEdges aid_p) (edgesExtraIns newEdges aid_p)
          (edgesExtraShrOuts newEdges aid_p) (edgesExtraShrIns newEdges aid_p) := by
  intro r hr hn bp bm hmem_pr
  have hr_ni : r ∈ a.nestedInner := List.contains_iff_mem.mp hn
  have hback_bp : ρ_abs.getBack ((lookupRegionAbsId? (a.pipeIds.zip a.nestedInner) r).getD 0) = some bp := by
    have hb_e := hback _ hmem_pr; simp only [↓reduceIte] at hb_e; exact hb_e.1
  exact to_ownAbsList_pipe_br hne hoe hr_ni hpure hws2
    hret_child hret_regs hndR hlenA hinjM (houter_ok r hr_ni) hback_bp
    hb hmut_reg hmut_noself hmut_gb (hL_pipe_in r hr_ni)
    (hargs_slots_mk r hr).1 (hargs_slots_mk r hr).2 (hctx_resBor_pipe r hr_ni)
    hctx_resLoan (hctx_cons_pipe r hr_ni) (hctx_rem_pipe r hr_ni)
    (hctx_remShr_pipe r hr_ni)
    (fun ρ' hρ' => by
      have hmem := List.mem_filter.mp hρ'
      have ho := houter_ok r hr_ni ρ' hmem.1
      exact hctx_remShr_outer ρ' ho.1 (fun h => by simp at ho; exact absurd (List.contains_iff_mem.mp h) ho.2)
        r hr_ni (List.contains_iff_mem.mpr hmem.1))
    (fun ρ' hρ' hnc hc => hctx_edge_outer ρ' hρ' hnc r hr_ni hc)
    (hctx_child_pipe r hr_ni) (hctx_slot r hr_ni) (hreq_pipe r hr_ni)
    (hout_pipe r hr_ni) (hedges_p r hr_ni).1 (hedges_p r hr_ni).2
    (hedges_shr_emp ((lookupRegionAbsId? (a.pipeIds.zip a.nestedInner) r).getD 0))
    (ne_staticRegion_of_mem_of_not_contains hnoStaticReg hr)

private theorem mkNested_mainNest_br_aux
    {γt : LLBC.ThreadId} {E : CoPset}
    {ctx' : NestedResCtx GF}
    {fracsReq' fracsOut' : AbsId → FracMap}
    {backHVs : List (BackClosure Eff)} {ρ_abs : SemEnv Eff}
    {remAbs : RegionVar → List DataVal → IProp GF}
    {remAbsShr : RegionVar → IProp GF}
    {noPureShr : Bool}
    {a : NestedCallRsArgs}
    (hsrcTys : ∀ r ∈ a.fd.regions,
      a.fd.mainOutDataTysAt r =
        (a.borrowsOutOf r).map (fun kp => eraseTyData kp.2) ++
        (a.projMutOutDirOf r ++ a.projMutOutNestOf r).map (fun q => giveBackDataTy [r] q.1))
    (hA_in_vals_mk : ∀ r ∈ a.fd.regions, (a.A_in r).1 = a.A_in_dir r ++ a.A_in_nest r)
    (hL_nest_mk : ∀ r ∈ a.fd.regions, ∀ p ∈ (a.A_in_nest r).flatMap activeBorrowMutTys, a.L' p.1 = a.L p.1)
    (hno_pl_in_mk : ∀ r ∈ a.fd.regions, ∀ p ∈ (a.A_in r).2, p.isProjLoans = Bool.false ∧ p.isPending = Bool.false)
    (hin_loans_nil_mk : ∀ r ∈ a.fd.regions, ∀ w ∈ a.A_in_dir r ++ a.A_in_nest r, activeLoanMutTys w = [])
    (hargs_slots_mk : ∀ r ∈ a.fd.regions,
      a.projMutOutNestOf r = a.projMutOutNestConcOf r ++ a.projMutOutNestSymOf r ∧
      TyFlattenTargetMatchList r ((a.projMutOutNestConcOf r).map Prod.fst)
        (((a.A_in_nest r).flatMap activeBorrowMutTys).map fun p => eraseTyData p.2) ∧
      (∀ p ∈ (a.A_in_nest r).flatMap activeBorrowMutTys, isNestedMutSlot p.2 = Bool.false) ∧
      TyFlattenTargetMatchList r ((a.projMutOutDirOf r ++ a.projMutOutNestSymOf r).map Prod.fst)
        (((a.A_in r).2.filterMap AbsProj.projBorrowsSlotData?).map Prod.snd))
    (hnest_prep_mk : ∀ r ∈ a.nestedInner,
      (∀ p ∈ a.loansInOf r, isNestedMutSlot p.2 = Bool.false) ∧
      (∀ kp ∈ a.borrowsOutOf r, isNestedMutSlot kp.2 = Bool.false) ∧
      (a.projMutOutDirOf r = [] ∨ a.projMutOutNestConcOf r ++ a.projMutOutNestSymOf r = []) ∧
      (a.projMutInDirOf r = [] ∨ a.projMutInNestOf r = []))
    (hin_bsr_mk : ∀ r ℓ, ((a.A_in_dir r ++ a.A_in_nest r).any (Val.containsTopBorrowShrRes ℓ)) = Bool.true ↔
      ∃ x ∈ a.inShrs, x.1 = r ∧ x.2.1 = ℓ)
    (hb : RetOutBundleNested a.fd.retTy a.v_out a.A_out a.P_out a.v_ret_llbc a.hv_ret a.shrRets a.muts a.shrs a.syms a.symBs)
    (hmut_L : ∀ m ∈ a.muts, a.L' m.ℓ_out = m.ℓ_pl)
    (hshr_L : ∀ e ∈ a.shrs, a.L' e.ℓ_out = e.ℓ_pl)
    (hS_shrs : ∀ e ∈ a.shrs, a.S' e.ℓ_out = some (e.u_pl, e.hv))
    (hS_in : ∀ x ∈ a.inShrs, ∃ hv, a.S' x.2.1 = some (x.2.2.2, hv))
    (hS_sym_old : ∀ σ r_old, a.S_sym σ = some r_old → a.S_sym' σ = some r_old)
    (hnoStaticReg : a.fd.regions.contains staticRegion = Bool.false)
    (hpure : LeanDev.ITree.Iris.pureShrM GF Eff = Bool.true → noPureShr = Bool.false → (!a.fd.emitBack && !a.fd.hasNonStaticMutSignature) = Bool.true)
    (hback :
      ∀ entry ∈ pairRegionsWithNestedBacks a.fd.regions a.nestedInner backHVs,
        let aid_m := lookupRegionAbsId? (a.absIds.zip a.fd.regions) entry.1 |>.getD 0
        let aid_p := lookupRegionAbsId? (a.pipeIds.zip a.nestedInner) entry.1 |>.getD 0
        if entry.2.1 then
          match entry.2.2 with
          | [bp, bm] =>
            let A_m : RegionAbs := ⟨aid_m, [entry.1], (a.A_in entry.1).1 ++ (a.A_out entry.1).1,
              (a.A_in entry.1).2 ++ (a.A_out entry.1).2, [aid_p], [], noPureShr⟩
            let srcTys := a.fd.mainOutDataTysAt entry.1
            let tgtTys := A_m.allOutSlotData.map Prod.snd
            ρ_abs.getBack aid_p = some bp ∧
            ρ_abs.getBack aid_m = some
              (if srcTys == tgtTys then bm else wrapNestedMainBack srcTys tgtTys bm)
          | _ => False
        else
          match entry.2.2 with
          | [bm] => ρ_abs.getBack aid_m = some bm
          | _ => False)
    (hshrs_perm_at : ∀ r, (shrTokAt r a.shrRets).Perm
      (shrTokAt r (a.shrs.map fun e => (e.ρ, e.ℓ_pl, e.q, e.u_pl)) ++ shrTokAt r (a.symBs.flatMap RetSymBLeafN.shrRets)))
    (hhall_perm_L' : ∀ r, r ≠ staticRegion → (shrTokAt r a.allShrs).Perm
      (shrTokAt r (a.inShrs.map fun x => (x.1, a.L' x.2.1, x.2.2)) ++ shrTokAt r a.symShrs))
    (hout_no_bsr : ∀ r, ∀ v ∈ (a.A_out r).1, ∀ ℓ, v.containsTopBorrowShrRes ℓ = Bool.false)
    (hout_no_bms : ∀ r, ∀ v ∈ (a.A_out r).1, activeBorrowMutTys v = [])
    (hno_pb_out : ∀ r, ∀ p ∈ (a.A_out r).2, p.isProjBorrows = Bool.false ∧ p.isPending = Bool.false)
    (hno_triples : ∀ r ∈ a.fd.regions, ∀ w ∈ (a.A_in r).1 ++ (a.A_out r).1, ∀ ℓs p ℓ, ¬ valShrTriples w ℓs p ℓ)
    (hshrs_mem : ∀ r ∈ a.fd.regions, ∀ e ∈ a.shrs, e.ρ = r → ∀ edgeOutTys noPureShr,
      (RegionAbs.mk (lookupRegionAbsId? (a.absIds.zip a.fd.regions) r |>.getD 0) [r]
        ((a.A_in r).1 ++ (a.A_out r).1) ((a.A_in r).2 ++ (a.A_out r).2)
        (if a.nestedInner.contains r then [lookupRegionAbsId? (a.pipeIds.zip a.nestedInner) r |>.getD 0] else [])
        edgeOutTys noPureShr).containsLoanShr e.ℓ_out = Bool.true)
    (hbor_fa_L' : ∀ r ∈ a.fd.regions, List.Forall₂ (fun kp sl => kp.1 = a.L' sl.1 ∧ kp.2 = sl.2)
      (a.borrowsOutOf r) ((a.A_in_dir r).flatMap activeBorrowMutTys))
    (hctx_rem_pipe : ∀ r ∈ a.nestedInner,
      ∀ v, ctx'.remAbs (lookupRegionAbsId? (a.pipeIds.zip a.nestedInner) r |>.getD 0)
        (lookupRegionAbsId? (a.absIds.zip a.fd.regions) r |>.getD 0) v = remAbs r v)
    (hctx_remShr_pipe : ∀ r ∈ a.nestedInner,
      ctx'.remAbsShr (lookupRegionAbsId? (a.pipeIds.zip a.nestedInner) r |>.getD 0)
        (lookupRegionAbsId? (a.absIds.zip a.fd.regions) r |>.getD 0) = remAbsShr r)
    (hctx_cons_main_in : ∀ r ∈ a.nestedInner,
      ctx'.consumers (lookupRegionAbsId? (a.absIds.zip a.fd.regions) r |>.getD 0) = [])
    (hctx_child_main_in : ∀ r ∈ a.nestedInner,
      ctx'.childTys (lookupRegionAbsId? (a.absIds.zip a.fd.regions) r |>.getD 0) = [])
    (hctx_edge_pipe : ∀ r ∈ a.nestedInner,
      ctx'.edgeChildTys (lookupRegionAbsId? (a.pipeIds.zip a.nestedInner) r |>.getD 0)
        (lookupRegionAbsId? (a.absIds.zip a.fd.regions) r |>.getD 0) = a.fd.remSlotTysFor r)
    (hreq_main : ∀ r ∈ a.fd.regions,
      fracsReq' (lookupRegionAbsId? (a.absIds.zip a.fd.regions) r |>.getD 0) =
        shrFoldNested ((a.shrs.filter (fun e => e.ρ == r)).map fun e => (e.ρ, e.ℓ_out, e.q, e.u_pl)))
    (hout_main : ∀ r ∈ a.fd.regions,
      fracsOut' (lookupRegionAbsId? (a.absIds.zip a.fd.regions) r |>.getD 0) =
        shrFoldNested (a.inShrs.filter (fun x => x.1 == r)))
    (harg_pm_nest : ∀ r ∈ a.fd.regions, ∀ hvs, hvs.length = (a.projMutOutNestConcOf r).length →
      concreteProjMut (GF := GF) γt r (a.projMutOutNestConcOf r) hvs ⊢
        absMutBorrowOutputsNested (GF := GF) γt a.L ctx'
          ((a.A_in_nest r).flatMap activeBorrowMutTys)
          (flattenDataValsToTys
            ((a.projMutOutNestConcOf r).map fun q => giveBackDataTy [r] q.1)
            (((a.A_in_nest r).flatMap activeBorrowMutTys).map fun p => eraseTyData p.2) hvs))
    (harg_pm_out : ∀ r ∈ a.fd.regions, ∀ hvs, hvs.length = (a.projMutOutDirOf r ++ a.projMutOutNestSymOf r).length →
      concreteProjMut (GF := GF) γt r (a.projMutOutDirOf r ++ a.projMutOutNestSymOf r) hvs ⊢
        absProjMutOutputs (GF := GF) γt a.S_sym (a.A_in r).2
          (flattenDataValsToTys
            ((a.projMutOutDirOf r ++ a.projMutOutNestSymOf r).map fun q => giveBackDataTy [r] q.1)
            (((a.A_in r).2.filterMap AbsProj.projBorrowsSlotData?).map Prod.snd) hvs))
    (harg_ps_out : ∀ r, rawShrTokBag (GF := GF) γt (shrTokAt r a.symShrs) ∗
      concreteProjShr γt r (a.projShrOutDirOf r ++ a.projShrOutNestOf r) ⊢
      absProjShrOutputs γt a.S_sym (a.A_in r).2)
    (hret_pm_in : ∀ r, (a.projMutInDirOf r = [] ∨ a.projMutInNestOf r = []) →
      ∀ hvs, hvs.length = (a.projMutInDirOf r ++ a.projMutInNestOf r).length →
      absProjMutInputs (GF := GF) γt a.S_sym' (a.A_out r).2 hvs ⊢
        concreteProjMut γt r (a.projMutInDirOf r ++ a.projMutInNestOf r) hvs)
    (hret_ps_in : ∀ r, absProjShrInputs (GF := GF) γt a.S_sym' (a.A_out r).2 ⊢
      rawShrTokBag (GF := GF) γt (shrTokAt r (a.symBs.flatMap RetSymBLeafN.shrRets)) ∗
        concreteProjShr γt r (a.projShrInDirOf r ++ a.projShrInNestOf r))
    {newEdges : List (HandoffEdge GF)}
    (hedges_m : ∀ r ∈ a.nestedInner,
      let aid_m := (lookupRegionAbsId? (a.absIds.zip a.fd.regions) r).getD 0
      edgesExtraOuts newEdges aid_m = [] ∧ edgesExtraIns newEdges aid_m = [])
    (hedges_shr_out : ∀ r ∈ a.nestedInner,
      edgesExtraShrOuts newEdges ((lookupRegionAbsId? (a.absIds.zip a.fd.regions) r).getD 0) = [])
    (hedges_shr_in : ∀ r ∈ a.fd.regions,
      edgesExtraShrIns newEdges ((lookupRegionAbsId? (a.absIds.zip a.fd.regions) r).getD 0) = [])
    (ha_loansIn : ∀ r, a.loansInOf r = llbcLoansAt r a.fd.retTy a.v_ret_llbc)
    (ha_projMutIn : ∀ r, a.projMutInDirOf r ++ a.projMutInNestOf r =
      llbcMutProjSlotsAt r a.fd.retTy a.v_ret_llbc ++ llbcNestedRetMutProjSlotsAt r a.fd.retTy a.v_ret_llbc) :
    ∀ r ∈ a.fd.regions, a.nestedInner.contains r = Bool.true → ∀ bp bm,
      (r, Bool.true, [bp, bm]) ∈ pairRegionsWithNestedBacks a.fd.regions a.nestedInner backHVs →
      let aid_p := (lookupRegionAbsId? (a.pipeIds.zip a.nestedInner) r).getD 0
      let aid_m := (lookupRegionAbsId? (a.absIds.zip a.fd.regions) r).getD 0
      let A_m : RegionAbs := ⟨aid_m, [r], (a.A_in r).1 ++ (a.A_out r).1, (a.A_in r).2 ++ (a.A_out r).2, [aid_p], [], noPureShr⟩
      nestedMainNestEntry γt E remAbs remAbsShr a r bm ⊢ OwnAbsEntryNested γt E a.L' a.S' a.S_sym' ρ_abs ctx'
        (fracsReq' aid_m) (fracsOut' aid_m) A_m
        (edgesExtraOuts newEdges aid_m) (edgesExtraIns newEdges aid_m)
        (edgesExtraShrOuts newEdges aid_m) (edgesExtraShrIns newEdges aid_m) := by
  intro r hr hn bp bm hmem_pr
  have hr_ni : r ∈ a.nestedInner := List.contains_iff_mem.mp hn
  have hback_bm : ρ_abs.getBack ((lookupRegionAbsId? (a.absIds.zip a.fd.regions) r).getD 0) = some
      (let tgtTys := (RegionAbs.mk ((lookupRegionAbsId? (a.absIds.zip a.fd.regions) r).getD 0) [r]
        ((a.A_in r).1 ++ (a.A_out r).1) ((a.A_in r).2 ++ (a.A_out r).2)
        [(lookupRegionAbsId? (a.pipeIds.zip a.nestedInner) r).getD 0] [] noPureShr).allOutSlotData.map Prod.snd
       if a.fd.mainOutDataTysAt r == tgtTys then bm else wrapNestedMainBack (a.fd.mainOutDataTysAt r) tgtTys bm) := by
    have hb_e := hback _ hmem_pr; simp only [↓reduceIte] at hb_e; exact hb_e.2
  obtain ⟨hloans_nn, hbor_nn, hno_mix_in, hno_mix_out⟩ := hnest_prep_mk r hr_ni
  have hslots_split := (hargs_slots_mk r hr).1
  have hr_ns : r ≠ staticRegion := ne_staticRegion_of_mem_of_not_contains hnoStaticReg hr
  exact mkNested_mainNest_br_core (GF := GF) (γt := γt) (E := E) (a := a)
    hr hr_ni hr_ns hpure hback_bm (hsrcTys r hr) (hA_in_vals_mk r hr) hloans_nn hbor_nn
    hno_mix_in hno_mix_out hslots_split
    (hargs_slots_mk r hr).2.1 (hargs_slots_mk r hr).2.2.2
    (hargs_slots_mk r hr).2.2.1 (hL_nest_mk r hr) hS_sym_old
    (harg_pm_nest r hr) (harg_pm_out r hr) (harg_ps_out r)
    (hctx_child_main_in r hr_ni) (hno_pl_in_mk r hr) (hno_pb_out r)
    hb (by rw [ha_loansIn r]; exact hb.mut_llbc r) (by rw [ha_projMutIn r]; exact hb.projLoans_len r)
    hmut_L hshr_L (hin_loans_nil_mk r hr) (hout_no_bms r) (hbor_fa_L' r hr)
    (hshrs_perm_at r) (hhall_perm_L' r hr_ns) hS_shrs hS_in
    (fun e he hρ => by simpa only [hn, ↓reduceIte] using hshrs_mem r hr e he hρ [] noPureShr)
    (hin_bsr_mk r) (hout_no_bsr r) (hctx_rem_pipe r hr_ni) (hctx_remShr_pipe r hr_ni)
    (hctx_cons_main_in r hr_ni) (hret_pm_in r) (hret_ps_in r)
    (congrArg List.length (hctx_edge_pipe r hr_ni)) (hreq_main r hr) (hout_main r hr)
    (hedges_m r hr_ni).1 (hedges_m r hr_ni).2
    (hedges_shr_out r hr_ni) (hedges_shr_in r hr) (hno_triples r hr)

private theorem mkNested_mainOut_br_aux
    {γt : LLBC.ThreadId} {E : CoPset}
    {ctx' : NestedResCtx GF}
    {fracsReq' fracsOut' : AbsId → FracMap}
    {backHVs : List (BackClosure Eff)} {ρ_abs : SemEnv Eff}
    {resBor : LLBC.Loan → LLBC.Val → ShrList → IProp GF}
    {resLoan : LLBC.Loan → LLBC.Val → ShrList → DataVal → IProp GF}
    {outerChildEdge : RegionVar → RegionVar → List DataVal → IProp GF}
    {outerChildEdgeShr : RegionVar → RegionVar → IProp GF}
    {outerEdgeTys : RegionVar → RegionVar → List DataTy}
    {noPureShr : Bool}
    {a : NestedCallRsArgs}
    (ha_projMutOutDir : ∀ r, a.projMutOutDirOf r =
      (a.fd.params.zip a.arg_llbcs).flatMap fun q => llbcMutProjSlotsAt r q.1.2 q.2)
    (hA_in_vals_mk : ∀ r ∈ a.fd.regions, (a.A_in r).1 = a.A_in_dir r ++ a.A_in_nest r)
    (hno_pl_in_mk : ∀ r ∈ a.fd.regions, ∀ p ∈ (a.A_in r).2, p.isProjLoans = Bool.false ∧ p.isPending = Bool.false)
    (hin_loans_nil_mk : ∀ r ∈ a.fd.regions, ∀ w ∈ a.A_in_dir r ++ a.A_in_nest r, activeLoanMutTys w = [])
    (hfm_sym_mk : ∀ r ∈ a.fd.regions,
      TyFlattenTargetMatchList r ((a.projMutOutDirOf r ++ a.projMutOutNestSymOf r).map Prod.fst)
        (((a.A_in r).2.filterMap AbsProj.projBorrowsSlotData?).map Prod.snd))
    (hout_prep_mk : ∀ r ∈ a.fd.regions, a.nestedInner.contains r = Bool.false →
      (a.A_in_nest r).flatMap activeBorrowMutTys = [] ∧
      a.projMutOutNestSymOf r = [] ∧ a.projMutInNestOf r = [] ∧
      a.projShrInNestOf r = [] ∧ a.projShrOutNestOf r = [])
    (hin_bsr_mk : ∀ r ℓ, ((a.A_in_dir r ++ a.A_in_nest r).any (Val.containsTopBorrowShrRes ℓ)) = Bool.true ↔
      ∃ x ∈ a.inShrs, x.1 = r ∧ x.2.1 = ℓ)
    (hb : RetOutBundleNested a.fd.retTy a.v_out a.A_out a.P_out a.v_ret_llbc a.hv_ret a.shrRets a.muts a.shrs a.syms a.symBs)
    (hmut_L : ∀ m ∈ a.muts, a.L' m.ℓ_out = m.ℓ_pl)
    (hshr_L : ∀ e ∈ a.shrs, a.L' e.ℓ_out = e.ℓ_pl)
    (hS_shrs : ∀ e ∈ a.shrs, a.S' e.ℓ_out = some (e.u_pl, e.hv))
    (hS_in : ∀ x ∈ a.inShrs, ∃ hv, a.S' x.2.1 = some (x.2.2.2, hv))
    (hS_sym_old : ∀ σ r_old, a.S_sym σ = some r_old → a.S_sym' σ = some r_old)
    (hnoStaticReg : a.fd.regions.contains staticRegion = Bool.false)
    (hpure : LeanDev.ITree.Iris.pureShrM GF Eff = Bool.true → noPureShr = Bool.false → (!a.fd.emitBack && !a.fd.hasNonStaticMutSignature) = Bool.true)
    (hback :
      ∀ entry ∈ pairRegionsWithNestedBacks a.fd.regions a.nestedInner backHVs,
        let aid_m := lookupRegionAbsId? (a.absIds.zip a.fd.regions) entry.1 |>.getD 0
        let aid_p := lookupRegionAbsId? (a.pipeIds.zip a.nestedInner) entry.1 |>.getD 0
        if entry.2.1 then
          match entry.2.2 with
          | [bp, bm] =>
            let A_m : RegionAbs := ⟨aid_m, [entry.1], (a.A_in entry.1).1 ++ (a.A_out entry.1).1,
              (a.A_in entry.1).2 ++ (a.A_out entry.1).2, [aid_p], [], noPureShr⟩
            let srcTys := a.fd.mainOutDataTysAt entry.1
            let tgtTys := A_m.allOutSlotData.map Prod.snd
            ρ_abs.getBack aid_p = some bp ∧
            ρ_abs.getBack aid_m = some
              (if srcTys == tgtTys then bm else wrapNestedMainBack srcTys tgtTys bm)
          | _ => False
        else
          match entry.2.2 with
          | [bm] => ρ_abs.getBack aid_m = some bm
          | _ => False)
    (hshrs_perm_at : ∀ r, (shrTokAt r a.shrRets).Perm
      (shrTokAt r (a.shrs.map fun e => (e.ρ, e.ℓ_pl, e.q, e.u_pl)) ++ shrTokAt r (a.symBs.flatMap RetSymBLeafN.shrRets)))
    (hhall_perm_L' : ∀ r, r ≠ staticRegion → (shrTokAt r a.allShrs).Perm
      (shrTokAt r (a.inShrs.map fun x => (x.1, a.L' x.2.1, x.2.2)) ++ shrTokAt r a.symShrs))
    (hout_no_bsr : ∀ r, ∀ v ∈ (a.A_out r).1, ∀ ℓ, v.containsTopBorrowShrRes ℓ = Bool.false)
    (hout_no_bms : ∀ r, ∀ v ∈ (a.A_out r).1, activeBorrowMutTys v = [])
    (hno_pb_out : ∀ r, ∀ p ∈ (a.A_out r).2, p.isProjBorrows = Bool.false ∧ p.isPending = Bool.false)
    (hno_triples : ∀ r ∈ a.fd.regions, ∀ w ∈ (a.A_in r).1 ++ (a.A_out r).1, ∀ ℓs p ℓ, ¬ valShrTriples w ℓs p ℓ)
    (hshrs_mem : ∀ r ∈ a.fd.regions, ∀ e ∈ a.shrs, e.ρ = r → ∀ edgeOutTys noPureShr,
      (RegionAbs.mk (lookupRegionAbsId? (a.absIds.zip a.fd.regions) r |>.getD 0) [r]
        ((a.A_in r).1 ++ (a.A_out r).1) ((a.A_in r).2 ++ (a.A_out r).2)
        (if a.nestedInner.contains r then [lookupRegionAbsId? (a.pipeIds.zip a.nestedInner) r |>.getD 0] else [])
        edgeOutTys noPureShr).containsLoanShr e.ℓ_out = Bool.true)
    (hbor_fa_L' : ∀ r ∈ a.fd.regions, List.Forall₂ (fun kp sl => kp.1 = a.L' sl.1 ∧ kp.2 = sl.2)
      (a.borrowsOutOf r) ((a.A_in_dir r).flatMap activeBorrowMutTys))
    (hctx_resBor_dir : ∀ r ∈ a.fd.regions, ∀ p ∈ (a.A_in_dir r).flatMap activeBorrowMutTys,
      isNestedMutSlot p.2 = Bool.true → ctx'.resBor p.1 = resBor (a.L' p.1))
    (hctx_resLoan : ∀ m ∈ a.muts, ctx'.resLoan m.ℓ_out = resLoan m.ℓ_pl)
    (hctx_rem_main : ∀ r ∈ a.fd.regions, ∀ cid v,
      ctx'.remAbs (lookupRegionAbsId? (a.absIds.zip a.fd.regions) r |>.getD 0) cid v = iprop(emp))
    (hctx_remShr_outer : ∀ ρ' ∈ a.fd.regions, ¬ a.nestedInner.contains ρ' = Bool.true →
      ∀ ρ_in ∈ a.nestedInner, (a.outerOf ρ_in).contains ρ' = Bool.true →
        ctx'.remAbsShr (lookupRegionAbsId? (a.absIds.zip a.fd.regions) ρ' |>.getD 0)
          (lookupRegionAbsId? (a.pipeIds.zip a.nestedInner) ρ_in |>.getD 0) =
          outerChildEdgeShr ρ' ρ_in)
    (hctx_cons_outer : ∀ ρ' ∈ a.fd.regions, ¬ a.nestedInner.contains ρ' = Bool.true →
      ctx'.consumers (lookupRegionAbsId? (a.absIds.zip a.fd.regions) ρ' |>.getD 0) =
        (a.nestedInner.filter (fun ρ_in => (a.outerOf ρ_in).contains ρ')).map
          fun ρ_in => lookupRegionAbsId? (a.pipeIds.zip a.nestedInner) ρ_in |>.getD 0)
    (hctx_edge_main : ∀ r ∈ a.fd.regions, ¬ a.nestedInner.contains r = Bool.true →
      ∀ ρ_in ∈ a.nestedInner.filter (fun ρ_in => (a.outerOf ρ_in).contains r),
        ctx'.edgeChildTys ((lookupRegionAbsId? (a.absIds.zip a.fd.regions) r).getD 0)
          ((lookupRegionAbsId? (a.pipeIds.zip a.nestedInner) ρ_in).getD 0) =
          ctx'.childTys ((lookupRegionAbsId? (a.absIds.zip a.fd.regions) r).getD 0))
    (hctx_child_outer : ∀ ρ' ∈ a.fd.regions, ¬ a.nestedInner.contains ρ' = Bool.true →
      ctx'.childTys ((lookupRegionAbsId? (a.absIds.zip a.fd.regions) ρ').getD 0) = a.fd.outerChildDataTysAt ρ')
    (hreq_main : ∀ r ∈ a.fd.regions,
      fracsReq' (lookupRegionAbsId? (a.absIds.zip a.fd.regions) r |>.getD 0) =
        shrFoldNested ((a.shrs.filter (fun e => e.ρ == r)).map fun e => (e.ρ, e.ℓ_out, e.q, e.u_pl)))
    (hout_main : ∀ r ∈ a.fd.regions,
      fracsOut' (lookupRegionAbsId? (a.absIds.zip a.fd.regions) r |>.getD 0) =
        shrFoldNested (a.inShrs.filter (fun x => x.1 == r)))
    (harg_pm_out : ∀ r ∈ a.fd.regions, ∀ hvs, hvs.length = (a.projMutOutDirOf r ++ a.projMutOutNestSymOf r).length →
      concreteProjMut (GF := GF) γt r (a.projMutOutDirOf r ++ a.projMutOutNestSymOf r) hvs ⊢
        absProjMutOutputs (GF := GF) γt a.S_sym (a.A_in r).2
          (flattenDataValsToTys
            ((a.projMutOutDirOf r ++ a.projMutOutNestSymOf r).map fun q => giveBackDataTy [r] q.1)
            (((a.A_in r).2.filterMap AbsProj.projBorrowsSlotData?).map Prod.snd) hvs))
    (harg_ps_out : ∀ r, rawShrTokBag (GF := GF) γt (shrTokAt r a.symShrs) ∗
      concreteProjShr γt r (a.projShrOutDirOf r ++ a.projShrOutNestOf r) ⊢
      absProjShrOutputs γt a.S_sym (a.A_in r).2)
    (hret_pm_in : ∀ r, (a.projMutInDirOf r = [] ∨ a.projMutInNestOf r = []) →
      ∀ hvs, hvs.length = (a.projMutInDirOf r ++ a.projMutInNestOf r).length →
      absProjMutInputs (GF := GF) γt a.S_sym' (a.A_out r).2 hvs ⊢
        concreteProjMut γt r (a.projMutInDirOf r ++ a.projMutInNestOf r) hvs)
    (hret_ps_in : ∀ r, absProjShrInputs (GF := GF) γt a.S_sym' (a.A_out r).2 ⊢
      rawShrTokBag (GF := GF) γt (shrTokAt r (a.symBs.flatMap RetSymBLeafN.shrRets)) ∗
        concreteProjShr γt r (a.projShrInDirOf r ++ a.projShrInNestOf r))
    {newEdges : List (HandoffEdge GF)}
    (hedges_o : ∀ r ∈ a.fd.regions, ¬ r ∈ a.nestedInner →
      let aid_m := (lookupRegionAbsId? (a.absIds.zip a.fd.regions) r).getD 0
      edgesExtraOuts newEdges aid_m =
        (a.nestedInner.filter (fun ρ_in => (a.outerOf ρ_in).contains r)).map
          (fun ρ_in => ((lookupRegionAbsId? (a.pipeIds.zip a.nestedInner) ρ_in).getD 0, outerChildEdge r ρ_in)) ∧
      edgesExtraIns newEdges aid_m = [])
    (hedges_shr_emp : ∀ aid p, p ∈ edgesExtraShrOuts newEdges aid → p.2 = iprop(emp))
    (ha_loansIn : ∀ r, a.loansInOf r = llbcLoansAt r a.fd.retTy a.v_ret_llbc)
    (ha_projMutIn : ∀ r, a.projMutInDirOf r ++ a.projMutInNestOf r =
      llbcMutProjSlotsAt r a.fd.retTy a.v_ret_llbc ++ llbcNestedRetMutProjSlotsAt r a.fd.retTy a.v_ret_llbc) :
    ∀ r ∈ a.fd.regions, a.nestedInner.contains r = Bool.false → ∀ bm,
      (r, Bool.false, [bm]) ∈ pairRegionsWithNestedBacks a.fd.regions a.nestedInner backHVs →
      let aid_m := (lookupRegionAbsId? (a.absIds.zip a.fd.regions) r).getD 0
      let outEdges := (a.nestedInner.filter (fun r_in => (a.outerOf r_in).contains r)).filterMap fun r_in =>
        (lookupRegionAbsId? (a.pipeIds.zip a.nestedInner) r_in).map fun id_p => (id_p, outerEdgeTys r r_in)
      let A_m : RegionAbs := ⟨aid_m, [r], (a.A_in r).1 ++ (a.A_out r).1, (a.A_in r).2 ++ (a.A_out r).2, [], outEdges, noPureShr⟩
      nestedMainOutEntry γt E resBor resLoan outerChildEdge outerChildEdgeShr a r bm ⊢
        OwnAbsEntryNested γt E a.L' a.S' a.S_sym' ρ_abs ctx'
          (fracsReq' aid_m) (fracsOut' aid_m) A_m
          (edgesExtraOuts newEdges aid_m) (edgesExtraIns newEdges aid_m)
          (edgesExtraShrOuts newEdges aid_m) (edgesExtraShrIns newEdges aid_m) := by
  intro r hr hnf bm hmem_pr
  have hback_bm : ρ_abs.getBack ((lookupRegionAbsId? (a.absIds.zip a.fd.regions) r).getD 0) = some bm := by
    have hb_e := hback _ hmem_pr; simp only [Bool.false_eq_true, ↓reduceIte] at hb_e; exact hb_e
  have hedge := hedges_o r hr (fun hm => Bool.noConfusion ((List.contains_iff_mem.mpr hm).symm.trans hnf))
  have hout_r := hout_prep_mk r hr hnf
  have h_no_pair : ∀ τ ∈ (a.projMutOutDirOf r ++ a.projMutOutNestSymOf r).map Prod.fst,
      ∀ τ₀ τ₁, τ ≠ .pair τ₀ τ₁ := by
    rw [hout_r.2.1, List.append_nil, ha_projMutOutDir r]
    intro τ hτ
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hτ
    rw [List.mem_flatMap] at hq
    obtain ⟨⟨⟨_, τ_p⟩, v_l⟩, _, hql⟩ := hq
    exact llbcMutProjSlotsAt_no_pair r τ_p v_l q hql
  have hnf' : ¬ a.nestedInner.contains r = Bool.true := fun hc => Bool.noConfusion (hc.symm.trans hnf)
  have hr_ns : r ≠ staticRegion := ne_staticRegion_of_mem_of_not_contains hnoStaticReg hr
  dsimp only [nestedMainOutEntry]
  exact mkNested_mainOut_br_core (GF := GF) (γt := γt) (E := E) (outerEdgeTys := outerEdgeTys)
    (aid_m := (lookupRegionAbsId? (a.absIds.zip a.fd.regions) r).getD 0)
    (extraShrOutM := edgesExtraShrOuts newEdges ((lookupRegionAbsId? (a.absIds.zip a.fd.regions) r).getD 0))
    (extraShrInM := edgesExtraShrIns newEdges ((lookupRegionAbsId? (a.absIds.zip a.fd.regions) r).getD 0)) (a := a)
    hr hr_ns hpure hback_bm (hA_in_vals_mk r hr) (hno_pl_in_mk r hr) (hno_pb_out r)
    hout_r h_no_pair (hfm_sym_mk r hr)
    hb (by rw [ha_loansIn r]; exact hb.mut_llbc r) (by rw [ha_projMutIn r]; exact hb.projLoans_len r)
    hmut_L hctx_resLoan hshr_L (hin_loans_nil_mk r hr) (hout_no_bms r)
    (hbor_fa_L' r hr) (hctx_resBor_dir r hr) (hret_pm_in r) (harg_pm_out r hr)
    (hret_ps_in r) (harg_ps_out r) hS_sym_old (hctx_rem_main r hr)
    (fun ρ_in hρ_in => hctx_remShr_outer r hr hnf' ρ_in (List.mem_filter.mp hρ_in).1 (List.mem_filter.mp hρ_in).2)
    (hctx_cons_outer r hr hnf') (hctx_edge_main r hr hnf')
    (congrArg List.length (hctx_child_outer r hr hnf'))
    (hreq_main r hr) (hout_main r hr) hedge.1 hedge.2
    (hedges_shr_emp ((lookupRegionAbsId? (a.absIds.zip a.fd.regions) r).getD 0))
    (hshrs_perm_at r) (hhall_perm_L' r hr_ns) hS_shrs hS_in
    (fun e he hρ => by simpa only [hnf, Bool.false_eq_true, ↓reduceIte] using hshrs_mem r hr e he hρ _ noPureShr)
    (hin_bsr_mk r) (hout_no_bsr r) (hno_triples r hr)

private theorem mkNested_ctx_edges_aux
    {ctx' : NestedResCtx GF}
    {outerChildEdge : RegionVar → RegionVar → List DataVal → IProp GF}
    {a : NestedCallRsArgs}
    (hne : a.nestedInner = nestedInnerRegionsOf a.fd.regions (a.fd.params.map Prod.snd) a.fd.retTy)
    (hoe : a.outerOf = outerRegionsOfInnerTys (a.fd.params.map Prod.snd) a.fd.retTy)
    (hndR : a.fd.regions.Nodup)
    (hsub_ni : ∀ r ∈ a.nestedInner, r ∈ a.fd.regions)
    (hndNI : a.nestedInner.Nodup)
    (hlenA : a.absIds.length = a.fd.regions.length)
    (hlenP : a.pipeIds.length = a.nestedInner.length)
    (hnd_ids : (a.absIds ++ a.pipeIds).Nodup)
    (hws2 : wellShapedNested2Sig a.fd.regions (a.fd.params.map Prod.snd) a.fd.retTy = Bool.true)
    (hret_regs : ∀ ρ ∈ a.fd.retTy.nonStaticRegions, ρ ∈ a.fd.regions)
    (houter_ok : ∀ r ∈ a.nestedInner, ∀ ρ' ∈ a.outerOf r, ρ' ∈ a.fd.regions ∧ !a.nestedInner.contains ρ' = Bool.true)
    (hctx_cons_pipe : ∀ r ∈ a.nestedInner,
      ctx'.consumers (lookupRegionAbsId? (a.pipeIds.zip a.nestedInner) r |>.getD 0) =
        [lookupRegionAbsId? (a.absIds.zip a.fd.regions) r |>.getD 0])
    (hctx_cons_outer : ∀ ρ' ∈ a.fd.regions, ¬ a.nestedInner.contains ρ' = Bool.true →
      ctx'.consumers (lookupRegionAbsId? (a.absIds.zip a.fd.regions) ρ' |>.getD 0) =
        (a.nestedInner.filter (fun ρ_in => (a.outerOf ρ_in).contains ρ')).map
          fun ρ_in => lookupRegionAbsId? (a.pipeIds.zip a.nestedInner) ρ_in |>.getD 0)
    (hctx_edge_outer : ∀ ρ' ∈ a.fd.regions, ¬ a.nestedInner.contains ρ' = Bool.true →
      ∀ ρ_in ∈ a.nestedInner, (a.outerOf ρ_in).contains ρ' = Bool.true →
        ctx'.edgeChildTys (lookupRegionAbsId? (a.absIds.zip a.fd.regions) ρ' |>.getD 0)
          (lookupRegionAbsId? (a.pipeIds.zip a.nestedInner) ρ_in |>.getD 0) =
          a.fd.outerEdgeDataTysAt ρ' ρ_in)
    (hctx_edge_pipe : ∀ r ∈ a.nestedInner,
      ctx'.edgeChildTys (lookupRegionAbsId? (a.pipeIds.zip a.nestedInner) r |>.getD 0)
        (lookupRegionAbsId? (a.absIds.zip a.fd.regions) r |>.getD 0) = a.fd.remSlotTysFor r) :
    let id_main := fun r => (lookupRegionAbsId? (a.absIds.zip a.fd.regions) r).getD 0
    let id_pipe := fun r => (lookupRegionAbsId? (a.pipeIds.zip a.nestedInner) r).getD 0
    let newEdges : List (HandoffEdge GF) :=
      (a.fd.regions.filter (fun ρ' => !a.nestedInner.contains ρ')).flatMap fun ρ' =>
        (a.nestedInner.filter (fun ρ_in => (a.outerOf ρ_in).contains ρ')).map fun ρ_in =>
          ⟨id_main ρ', id_pipe ρ_in, outerChildEdge ρ' ρ_in, iprop(emp)⟩
    (∀ r₁ ∈ a.fd.regions, ∀ r₂ ∈ a.fd.regions, id_main r₁ = id_main r₂ → r₁ = r₂) ∧
    ((∀ r ∈ a.fd.regions, ¬ r ∈ a.nestedInner →
        edgesExtraOuts newEdges (id_main r) =
          (a.nestedInner.filter (fun ρ_in => (a.outerOf ρ_in).contains r)).map
            (fun ρ_in => (id_pipe ρ_in, outerChildEdge r ρ_in)) ∧
        edgesExtraIns newEdges (id_main r) = []) ∧
     (∀ r ∈ a.nestedInner,
        edgesExtraOuts newEdges (id_pipe r) = [] ∧
        (edgesExtraIns newEdges (id_pipe r)).Perm
          (((a.outerOf r).filter (fun ρ' => a.fd.regions.contains ρ')).map
            fun ρ' => (id_main ρ', outerChildEdge ρ' r))) ∧
     (∀ r ∈ a.nestedInner,
        edgesExtraOuts newEdges (id_main r) = [] ∧ edgesExtraIns newEdges (id_main r) = [])) ∧
    (∀ aid p, p ∈ edgesExtraShrOuts newEdges aid → p.2 = iprop(emp)) ∧
    (∀ r ∈ a.fd.regions, edgesExtraShrIns newEdges (id_main r) = []) ∧
    (∀ r ∈ a.nestedInner, edgesExtraShrOuts newEdges (id_main r) = []) ∧
    (∀ r ∈ a.nestedInner, ctx'.childTys (id_pipe r) = a.fd.remSlotTysFor r) ∧
    (∀ ρ' ∈ a.fd.regions, ¬ a.nestedInner.contains ρ' = Bool.true →
      ctx'.childTys (id_main ρ') = a.fd.outerChildDataTysAt ρ') ∧
    (∀ r ∈ a.fd.regions, ¬ a.nestedInner.contains r = Bool.true →
      ∀ ρ_in ∈ a.nestedInner.filter (fun ρ_in => (a.outerOf ρ_in).contains r),
        ctx'.edgeChildTys (id_main r) (id_pipe ρ_in) = ctx'.childTys (id_main r)) := by
  intro id_main id_pipe newEdges
  have ⟨hinjM, hinjP, hdisj_MP⟩ := funSpecPostNested_rs_inj_ids hndR hndNI
    hlenA hlenP hnd_ids
  have houter_nd : ∀ r ∈ a.nestedInner, (a.outerOf r).Nodup := fun r _ => by
    rw [hoe]; exact outerRegionsOfInnerTys_nodup _ _ _
  have hedges := newEdges_extraOuts_and_extraIns (GF := GF) a.outerOf outerChildEdge hndR hndNI
    houter_nd hinjM hinjP hdisj_MP hsub_ni houter_ok
  have hedges_shr_emp : ∀ aid p, p ∈ edgesExtraShrOuts newEdges aid → p.2 = iprop(emp) := by
    intro aid p hp
    dsimp only [edgesExtraShrOuts] at hp
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hp
    have he' := (List.mem_filter.mp he).1
    dsimp only [newEdges] at he'
    obtain ⟨ρ', _, he''⟩ := List.mem_flatMap.mp he'
    obtain ⟨ρ_in, _, rfl⟩ := List.mem_map.mp he''
    rfl
  have hedges_shr_in_main : ∀ r ∈ a.fd.regions, edgesExtraShrIns newEdges (id_main r) = [] := by
    intro r hr
    dsimp only [edgesExtraShrIns]
    rw [List.map_eq_nil_iff, List.filter_eq_nil_iff]
    intro e he hbeq
    dsimp only [newEdges] at he
    obtain ⟨ρ', _, he'⟩ := List.mem_flatMap.mp he
    obtain ⟨ρ_in, hρ_in, rfl⟩ := List.mem_map.mp he'
    dsimp only [id_main, id_pipe] at hbeq
    exact hdisj_MP r hr ρ_in (List.mem_filter.mp hρ_in).1 (beq_iff_eq.mp hbeq).symm
  have hedges_shr_out_main_in : ∀ r ∈ a.nestedInner, edgesExtraShrOuts newEdges (id_main r) = [] := by
    intro r hr
    dsimp only [edgesExtraShrOuts]
    rw [List.map_eq_nil_iff, List.filter_eq_nil_iff]
    intro e he hbeq
    dsimp only [newEdges] at he
    obtain ⟨ρ', hρ', he'⟩ := List.mem_flatMap.mp he
    obtain ⟨ρ_in, _, rfl⟩ := List.mem_map.mp he'
    have hρ'_mem := List.mem_filter.mp hρ'
    have hr_reg : r ∈ a.fd.regions := hsub_ni r hr
    dsimp only [id_main] at hbeq
    have heq_r := hinjM r hr_reg ρ' hρ'_mem.1 (beq_iff_eq.mp hbeq).symm
    subst heq_r
    exact absurd hr (by simpa using hρ'_mem.2)
  have hctx_child_pipe : ∀ r ∈ a.nestedInner, ctx'.childTys (id_pipe r) = a.fd.remSlotTysFor r := by
    intro r hr
    dsimp only [NestedResCtx.childTys, id_pipe]
    rw [hctx_cons_pipe r hr, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    exact hctx_edge_pipe r hr
  have hctx_child_outer : ∀ ρ' ∈ a.fd.regions, ¬ a.nestedInner.contains ρ' = Bool.true →
      ctx'.childTys (id_main ρ') = a.fd.outerChildDataTysAt ρ' := by
    intro ρ' hρ' hnf
    dsimp only [NestedResCtx.childTys, id_main]
    rw [hctx_cons_outer ρ' hρ' hnf, List.flatMap_map]
    dsimp only [FunDecl.outerChildDataTysAt, FunDecl.outerEdgeDataTysAt]
    rw [← hne, ← hoe]
    suffices hgen : ∀ l : List RegionVar,
        (∀ ρ_in ∈ l, ctx'.edgeChildTys (id_main ρ') (id_pipe ρ_in) = a.fd.outerEdgeDataTysAt ρ' ρ_in) →
        (l.flatMap fun ρ_in =>
          ctx'.edgeChildTys ((lookupRegionAbsId? (a.absIds.zip a.fd.regions) ρ').getD 0)
            ((lookupRegionAbsId? (a.pipeIds.zip a.nestedInner) ρ_in).getD 0)) =
          l.flatMap fun ρ_in => a.fd.outerEdgeDataTysAt ρ' ρ_in from
      hgen _ fun ρ_in hρ_in => by
        have hmem := List.mem_filter.mp hρ_in
        exact hctx_edge_outer ρ' hρ' hnf ρ_in hmem.1 hmem.2
    intro l; induction l with
    | nil => intro _; rfl
    | cons x xs ih =>
      intro hl
      simp only [List.flatMap_cons]
      congr 1
      · exact hl x List.mem_cons_self
      · exact ih fun y hy => hl y (List.mem_cons_of_mem _ hy)
  have hctx_edge_main : ∀ r ∈ a.fd.regions, ¬ a.nestedInner.contains r = Bool.true →
      ∀ ρ_in ∈ a.nestedInner.filter (fun ρ_in => (a.outerOf ρ_in).contains r),
        ctx'.edgeChildTys (id_main r) (id_pipe ρ_in) = ctx'.childTys (id_main r) := by
    intro r hr hnf ρ_in hρ_in
    have hmem := List.mem_filter.mp hρ_in
    rw [hctx_child_outer r hr hnf]
    have hedge_o := hctx_edge_outer r hr hnf ρ_in hmem.1 hmem.2
    dsimp only [id_main, id_pipe] at hedge_o ⊢
    rw [hedge_o]
    have hr_ni : ρ_in ∈ nestedInnerRegionsOf a.fd.regions (a.fd.params.map Prod.snd) a.fd.retTy := by
      rw [← hne]; exact hmem.1
    have hr_o : r ∈ outerRegionsOfInnerTys (a.fd.params.map Prod.snd) a.fd.retTy ρ_in := by
      rw [← hoe]; exact List.contains_iff_mem.mp hmem.2
    dsimp only [FunDecl.outerEdgeDataTysAt]
    exact (outActiveParent_unique_dataTys a.fd hws2 hret_regs hr_ni hr_o hr).symm
  exact ⟨hinjM, ⟨fun r hr hnr => hedges.1 r hr (fun hc => hnr (List.contains_iff_mem.mp hc)), hedges.2⟩,
    hedges_shr_emp, hedges_shr_in_main, hedges_shr_out_main_in,
    hctx_child_pipe, hctx_child_outer, hctx_edge_main⟩

private theorem mkNested_rs_body_prefix
    {γt : LLBC.ThreadId} {E : CoPset}
    {ctx' : NestedResCtx GF}
    {fracsReq' fracsOut' : AbsId → FracMap}
    {As : List RegionAbs}
    {backHVs : List (BackClosure Eff)}
    {resBor : LLBC.Loan → LLBC.Val → ShrList → IProp GF}
    {resLoan : LLBC.Loan → LLBC.Val → ShrList → DataVal → IProp GF}
    {remAbs : RegionVar → List DataVal → IProp GF}
    {outerChildEdge : RegionVar → RegionVar → List DataVal → IProp GF}
    {remAbsShr : RegionVar → IProp GF}
    {outerChildEdgeShr : RegionVar → RegionVar → IProp GF}
    {pipeChildTys : RegionVar → List DataTy}
    {outerEdgeTys : RegionVar → RegionVar → List DataTy}
    {noPureShr : Bool}
    {a : NestedCallRsArgs}
    (hAs_congr : As = buildNestedAbsList a.fd.regions a.nestedInner a.absIds a.pipeIds a.outerOf
      (fun _ => []) (fun r => a.P_in r ++ a.P_out r)
      (fun r => (a.A_in r).1 ++ (a.A_out r).1) (fun r => (a.A_in r).2 ++ (a.A_out r).2)
      pipeChildTys outerEdgeTys noPureShr)
    {newEdges : List (HandoffEdge GF)}
    {ρ_abs : SemEnv Eff}
    (hlen_back_mk : backHVs.length = a.fd.regions.length +
      (a.fd.regions.filter (fun r => a.nestedInner.contains r)).length)
    (hpipe_br : ∀ r ∈ a.fd.regions, a.nestedInner.contains r = Bool.true → ∀ bp bm,
      (r, Bool.true, [bp, bm]) ∈ pairRegionsWithNestedBacks a.fd.regions a.nestedInner backHVs →
      let aid_p := (lookupRegionAbsId? (a.pipeIds.zip a.nestedInner) r).getD 0
      let aid_m := (lookupRegionAbsId? (a.absIds.zip a.fd.regions) r).getD 0
      let waits := (a.outerOf r).filterMap (lookupRegionAbsId? (a.absIds.zip a.fd.regions))
      let A_p : RegionAbs := ⟨aid_p, [r], [], a.P_in r ++ a.P_out r, waits, [(aid_m, pipeChildTys r)], noPureShr⟩
      nestedPipeEntry γt E resBor resLoan remAbs outerChildEdge remAbsShr outerChildEdgeShr a r bp ⊢
        OwnAbsEntryNested γt E a.L' a.S' a.S_sym' ρ_abs ctx'
          (fracsReq' aid_p) (fracsOut' aid_p) A_p
          (edgesExtraOuts newEdges aid_p) (edgesExtraIns newEdges aid_p)
          (edgesExtraShrOuts newEdges aid_p) (edgesExtraShrIns newEdges aid_p))
    (hmainNest_br : ∀ r ∈ a.fd.regions, a.nestedInner.contains r = Bool.true → ∀ bp bm,
      (r, Bool.true, [bp, bm]) ∈ pairRegionsWithNestedBacks a.fd.regions a.nestedInner backHVs →
      let aid_p := (lookupRegionAbsId? (a.pipeIds.zip a.nestedInner) r).getD 0
      let aid_m := (lookupRegionAbsId? (a.absIds.zip a.fd.regions) r).getD 0
      let A_m : RegionAbs := ⟨aid_m, [r], (a.A_in r).1 ++ (a.A_out r).1, (a.A_in r).2 ++ (a.A_out r).2, [aid_p], [], noPureShr⟩
      nestedMainNestEntry γt E remAbs remAbsShr a r bm ⊢
        OwnAbsEntryNested γt E a.L' a.S' a.S_sym' ρ_abs ctx'
          (fracsReq' aid_m) (fracsOut' aid_m) A_m
          (edgesExtraOuts newEdges aid_m) (edgesExtraIns newEdges aid_m)
          (edgesExtraShrOuts newEdges aid_m) (edgesExtraShrIns newEdges aid_m))
    (hmainOut_br : ∀ r ∈ a.fd.regions, a.nestedInner.contains r = Bool.false → ∀ bm,
      (r, Bool.false, [bm]) ∈ pairRegionsWithNestedBacks a.fd.regions a.nestedInner backHVs →
      let aid_m := (lookupRegionAbsId? (a.absIds.zip a.fd.regions) r).getD 0
      let outEdges := (a.nestedInner.filter (fun r_in => (a.outerOf r_in).contains r)).filterMap fun r_in =>
        (lookupRegionAbsId? (a.pipeIds.zip a.nestedInner) r_in).map fun id_p => (id_p, outerEdgeTys r r_in)
      let A_m : RegionAbs := ⟨aid_m, [r], (a.A_in r).1 ++ (a.A_out r).1, (a.A_in r).2 ++ (a.A_out r).2, [], outEdges, noPureShr⟩
      nestedMainOutEntry γt E resBor resLoan outerChildEdge outerChildEdgeShr a r bm ⊢
        OwnAbsEntryNested γt E a.L' a.S' a.S_sym' ρ_abs ctx'
          (fracsReq' aid_m) (fracsOut' aid_m) A_m
          (edgesExtraOuts newEdges aid_m) (edgesExtraIns newEdges aid_m)
          (edgesExtraShrOuts newEdges aid_m) (edgesExtraShrIns newEdges aid_m)) :
    ([∗list] entry ∈ pairRegionsWithNestedBacks a.fd.regions a.nestedInner backHVs,
        let r := entry.1
        if entry.2.1 then
          match entry.2.2 with
          | [b_pipe, b_main] =>
              iprop(nestedPipeEntry γt E resBor resLoan remAbs outerChildEdge remAbsShr outerChildEdgeShr a r b_pipe ∗
                nestedMainNestEntry γt E remAbs remAbsShr a r b_main)
          | _ => iprop(False)
        else
          match entry.2.2 with
          | [b_main] => nestedMainOutEntry γt E resBor resLoan outerChildEdge outerChildEdgeShr a r b_main
          | _ => iprop(False)) ⊢
      OwnAbsListNested γt E a.L' a.S' a.S_sym' ρ_abs ctx' fracsReq' fracsOut' As
        (edgesExtraOuts newEdges) (edgesExtraIns newEdges)
        (edgesExtraShrOuts newEdges) (edgesExtraShrIns newEdges) := by
  have hprefix := buildNestedAbsPrefix_to_ownAbsList
    (L' := a.L') (S' := a.S') (S_sym' := a.S_sym') (ρ_abs := ρ_abs)
    (extraOutsOf := edgesExtraOuts newEdges) (extraInOf := edgesExtraIns newEdges)
    (extraShrOutsOf := edgesExtraShrOuts newEdges) (extraShrInOf := edgesExtraShrIns newEdges)
    a.fd.regions a.nestedInner a.absIds a.pipeIds a.outerOf
    (fun r => a.P_in r ++ a.P_out r) (fun r => (a.A_in r).2 ++ (a.A_out r).2)
    (fun r => (a.A_in r).1 ++ (a.A_out r).1)
    pipeChildTys outerEdgeTys noPureShr
    (nestedPipeEntry γt E resBor resLoan remAbs outerChildEdge remAbsShr outerChildEdgeShr a)
    (nestedMainNestEntry γt E remAbs remAbsShr a)
    (nestedMainOutEntry γt E resBor resLoan outerChildEdge outerChildEdgeShr a)
    a.fd.regions backHVs (fun _ h => h) hlen_back_mk hpipe_br hmainNest_br hmainOut_br
  have hstrip_body :
      buildNestedAbsPrefix a.fd.regions a.fd.regions a.nestedInner a.absIds a.pipeIds a.outerOf
        (fun _ => []) (fun r => a.P_in r ++ a.P_out r)
        (fun r => (a.A_in r).1 ++ (a.A_out r).1) (fun r => (a.A_in r).2 ++ (a.A_out r).2)
        pipeChildTys outerEdgeTys noPureShr = As :=
    hAs_congr.symm
  rw [hstrip_body] at hprefix
  exact hprefix

private theorem mkNested_pure_edges_aux
    {ctx' : NestedResCtx GF}
    {outerChildEdge : RegionVar → RegionVar → List DataVal → IProp GF}
    {a : NestedCallRsArgs}
    {newEdges : List (HandoffEdge GF)}
    (hnewEdges : newEdges =
      (a.fd.regions.filter (fun ρ' => !a.nestedInner.contains ρ')).flatMap fun ρ' =>
        (a.nestedInner.filter (fun ρ_in => (a.outerOf ρ_in).contains ρ')).map fun ρ_in =>
          ⟨(lookupRegionAbsId? (a.absIds.zip a.fd.regions) ρ').getD 0,
           (lookupRegionAbsId? (a.pipeIds.zip a.nestedInner) ρ_in).getD 0,
           outerChildEdge ρ' ρ_in, iprop(emp)⟩)
    (hne : a.nestedInner = nestedInnerRegionsOf a.fd.regions (a.fd.params.map Prod.snd) a.fd.retTy)
    (hoe : a.outerOf = outerRegionsOfInnerTys (a.fd.params.map Prod.snd) a.fd.retTy)
    (hndR : a.fd.regions.Nodup)
    (hndNI : a.nestedInner.Nodup)
    (hlenA : a.absIds.length = a.fd.regions.length)
    (hlenP : a.pipeIds.length = a.nestedInner.length)
    (hnd_ids : (a.absIds ++ a.pipeIds).Nodup)
    (hws2 : wellShapedNested2Sig a.fd.regions (a.fd.params.map Prod.snd) a.fd.retTy = Bool.true)
    (hret_child : retNestedChildMatchesErase a.fd.regions (a.fd.params.map Prod.snd) a.fd.retTy = Bool.true)
    (hret_regs : ∀ ρ ∈ a.fd.retTy.nonStaticRegions, ρ ∈ a.fd.regions)
    (hA_in_vals_mk : ∀ r ∈ a.fd.regions, (a.A_in r).1 = a.A_in_dir r ++ a.A_in_nest r)
    (hL_in_mk : ∀ r ∈ a.fd.regions, ∀ p ∈ (a.A_in_dir r).flatMap activeBorrowMutTys, a.L' p.1 = a.L p.1)
    (hL_inShrs : ∀ x ∈ a.inShrs, a.L' x.2.1 = a.L x.2.1)
    (hno_triples_in_mk : ∀ r ∈ a.fd.regions, ∀ w ∈ a.A_in_dir r ++ a.A_in_nest r, ∀ ℓs p ℓ, ¬ valShrTriples w ℓs p ℓ)
    (hbor_fa_mk : ∀ r ∈ a.fd.regions,
      List.Forall₂ (fun kp sl => kp.1 = a.L sl.1 ∧ kp.2 = sl.2)
        (a.borrowsOutOf r) ((a.A_in_dir r).flatMap activeBorrowMutTys))
    (hb : RetOutBundleNested a.fd.retTy a.v_out a.A_out a.P_out a.v_ret_llbc a.hv_ret a.shrRets a.muts a.shrs a.syms a.symBs)
    (hperm_all : (a.allShrs.filter (·.1 != staticRegion)).Perm (a.inShrs.map (fun x => (x.1, a.L x.2.1, x.2.2)) ++ a.symShrs))
    (hctx_cons_pipe : ∀ r ∈ a.nestedInner,
      ctx'.consumers (lookupRegionAbsId? (a.pipeIds.zip a.nestedInner) r |>.getD 0) =
        [lookupRegionAbsId? (a.absIds.zip a.fd.regions) r |>.getD 0])
    (hctx_cons_outer : ∀ ρ' ∈ a.fd.regions, ¬ a.nestedInner.contains ρ' = Bool.true →
      ctx'.consumers (lookupRegionAbsId? (a.absIds.zip a.fd.regions) ρ' |>.getD 0) =
        (a.nestedInner.filter (fun ρ_in => (a.outerOf ρ_in).contains ρ')).map
          fun ρ_in => lookupRegionAbsId? (a.pipeIds.zip a.nestedInner) ρ_in |>.getD 0)
    (hctx_edge_outer : ∀ ρ' ∈ a.fd.regions, ¬ a.nestedInner.contains ρ' = Bool.true →
      ∀ ρ_in ∈ a.nestedInner, (a.outerOf ρ_in).contains ρ' = Bool.true →
        ctx'.edgeChildTys (lookupRegionAbsId? (a.absIds.zip a.fd.regions) ρ' |>.getD 0)
          (lookupRegionAbsId? (a.pipeIds.zip a.nestedInner) ρ_in |>.getD 0) =
          a.fd.outerEdgeDataTysAt ρ' ρ_in)
    (hctx_edge_pipe : ∀ r ∈ a.nestedInner,
      ctx'.edgeChildTys (lookupRegionAbsId? (a.pipeIds.zip a.nestedInner) r |>.getD 0)
        (lookupRegionAbsId? (a.absIds.zip a.fd.regions) r |>.getD 0) = a.fd.remSlotTysFor r) :
    let id_main := fun r => (lookupRegionAbsId? (a.absIds.zip a.fd.regions) r).getD 0
    let id_pipe := fun r => (lookupRegionAbsId? (a.pipeIds.zip a.nestedInner) r).getD 0
    (∀ r ∈ a.nestedInner, r ∈ a.fd.regions) ∧
    (∀ r ∈ a.nestedInner, ∀ ρ' ∈ a.outerOf r, ρ' ∈ a.fd.regions ∧ !a.nestedInner.contains ρ' = Bool.true) ∧
    (∀ r, (shrTokAt r a.shrRets).Perm
      (shrTokAt r (a.shrs.map fun e => (e.ρ, e.ℓ_pl, e.q, e.u_pl)) ++ shrTokAt r (a.symBs.flatMap RetSymBLeafN.shrRets))) ∧
    (∀ r, r ≠ staticRegion → (shrTokAt r a.allShrs).Perm
      (shrTokAt r (a.inShrs.map fun x => (x.1, a.L' x.2.1, x.2.2)) ++ shrTokAt r a.symShrs)) ∧
    (∀ r, ∀ v ∈ (a.A_out r).1, ∀ ℓ, v.containsTopBorrowShrRes ℓ = Bool.false) ∧
    (∀ r, ∀ v ∈ (a.A_out r).1, activeBorrowMutTys v = []) ∧
    (∀ r, ∀ p ∈ (a.A_out r).2, p.isProjBorrows = Bool.false ∧ p.isPending = Bool.false) ∧
    (∀ r ∈ a.fd.regions, ∀ w ∈ (a.A_in r).1 ++ (a.A_out r).1, ∀ ℓs p ℓ, ¬ valShrTriples w ℓs p ℓ) ∧
    (∀ r ∈ a.fd.regions, ∀ e ∈ a.shrs, e.ρ = r → ∀ edgeOutTys noPureShr,
      (RegionAbs.mk (id_main r) [r] ((a.A_in r).1 ++ (a.A_out r).1) ((a.A_in r).2 ++ (a.A_out r).2)
        (if a.nestedInner.contains r then [id_pipe r] else []) edgeOutTys noPureShr).containsLoanShr e.ℓ_out = Bool.true) ∧
    (∀ m ∈ a.muts, isNestedMutSlot m.τ = Bool.true → m.τ.containsRegion m.ρ = Bool.false) ∧
    (∀ r' ∈ a.nestedInner, ∀ m ∈ a.muts, isNestedMutSlot m.τ = Bool.true →
      m.τ.containsRegion r' = Bool.true → giveBackDataTy? [r'] m.τ = some (eraseTyData m.τ)) ∧
    (∀ r ∈ a.fd.regions, List.Forall₂ (fun kp sl => kp.1 = a.L' sl.1 ∧ kp.2 = sl.2)
      (a.borrowsOutOf r) ((a.A_in_dir r).flatMap activeBorrowMutTys)) ∧
    (∀ r₁ ∈ a.fd.regions, ∀ r₂ ∈ a.fd.regions, id_main r₁ = id_main r₂ → r₁ = r₂) ∧
    ((∀ r ∈ a.fd.regions, ¬ r ∈ a.nestedInner →
        edgesExtraOuts newEdges (id_main r) =
          (a.nestedInner.filter (fun ρ_in => (a.outerOf ρ_in).contains r)).map
            (fun ρ_in => (id_pipe ρ_in, outerChildEdge r ρ_in)) ∧
        edgesExtraIns newEdges (id_main r) = []) ∧
     (∀ r ∈ a.nestedInner,
        edgesExtraOuts newEdges (id_pipe r) = [] ∧
        (edgesExtraIns newEdges (id_pipe r)).Perm
          (((a.outerOf r).filter (fun ρ' => a.fd.regions.contains ρ')).map
            fun ρ' => (id_main ρ', outerChildEdge ρ' r))) ∧
     (∀ r ∈ a.nestedInner,
        edgesExtraOuts newEdges (id_main r) = [] ∧ edgesExtraIns newEdges (id_main r) = [])) ∧
    (∀ aid p, p ∈ edgesExtraShrOuts newEdges aid → p.2 = iprop(emp)) ∧
    (∀ r ∈ a.fd.regions, edgesExtraShrIns newEdges (id_main r) = []) ∧
    (∀ r ∈ a.nestedInner, edgesExtraShrOuts newEdges (id_main r) = []) ∧
    (∀ r ∈ a.nestedInner, ctx'.childTys (id_pipe r) = a.fd.remSlotTysFor r) ∧
    (∀ ρ' ∈ a.fd.regions, ¬ a.nestedInner.contains ρ' = Bool.true →
      ctx'.childTys (id_main ρ') = a.fd.outerChildDataTysAt ρ') ∧
    (∀ r ∈ a.fd.regions, ¬ a.nestedInner.contains r = Bool.true →
      ∀ ρ_in ∈ a.nestedInner.filter (fun ρ_in => (a.outerOf ρ_in).contains r),
        ctx'.edgeChildTys (id_main r) (id_pipe ρ_in) = ctx'.childTys (id_main r)) := by
  intro id_main id_pipe
  subst hnewEdges
  obtain ⟨hsub_ni, houter_ok, hshrs_perm_at, hhall_perm_L', hout_no_bsr, hout_no_bms,
      hno_pb_out, hno_triples, hshrs_mem, hmut_noself, hmut_gb, hbor_fa_L'⟩ :=
    to_ownAbsList_pure_facts (_S_sym := a.S_sym) (_S_sym' := a.S_sym')
      (absIds := a.absIds) (pipeIds := a.pipeIds) (fd := a.fd)
      (A_in := a.A_in) (A_out := a.A_out)
      (A_in_dir := a.A_in_dir) (A_in_nest := a.A_in_nest) (P_out := a.P_out)
      (v_out := a.v_out) (v_ret_llbc := a.v_ret_llbc) (hv_ret := a.hv_ret)
      (muts := a.muts) (shrs := a.shrs) (syms := a.syms) (symBs := a.symBs)
      (inShrs := a.inShrs) (symShrs := a.symShrs) (allShrs := a.allShrs) (shrRets := a.shrRets)
      (nestedInner := a.nestedInner) (outerOf := a.outerOf) (borrowsOutOf := a.borrowsOutOf)
      hne hoe hws2 hret_child hA_in_vals_mk hb hL_in_mk hL_inShrs hperm_all hno_triples_in_mk hbor_fa_mk
  obtain ⟨hinjM, hedges, hedges_shr_emp, hedges_shr_in_main, hedges_shr_out_main_in,
      hctx_child_pipe, hctx_child_outer, hctx_edge_main⟩ :=
    mkNested_ctx_edges_aux (GF := GF) (ctx' := ctx') (outerChildEdge := outerChildEdge) (a := a)
      hne hoe hndR hsub_ni hndNI hlenA hlenP hnd_ids hws2 hret_regs houter_ok
      hctx_cons_pipe hctx_cons_outer hctx_edge_outer hctx_edge_pipe
  exact ⟨hsub_ni, houter_ok, hshrs_perm_at, hhall_perm_L', hout_no_bsr, hout_no_bms,
    hno_pb_out, hno_triples, hshrs_mem, hmut_noself, hmut_gb, hbor_fa_L',
    hinjM, hedges, hedges_shr_emp, hedges_shr_in_main, hedges_shr_out_main_in,
    hctx_child_pipe, hctx_child_outer, hctx_edge_main⟩

private theorem mkNested_rs_body_pipe_br
    {γt : LLBC.ThreadId} {E : CoPset}
    {ctx' : NestedResCtx GF}
    {fracsReq' fracsOut' : AbsId → FracMap}
    {backHVs : List (BackClosure Eff)} {ρ_abs : SemEnv Eff}
    {resBor : LLBC.Loan → LLBC.Val → ShrList → IProp GF}
    {resLoan : LLBC.Loan → LLBC.Val → ShrList → DataVal → IProp GF}
    {remAbs : RegionVar → List DataVal → IProp GF}
    {outerChildEdge : RegionVar → RegionVar → List DataVal → IProp GF}
    {remAbsShr : RegionVar → IProp GF}
    {outerChildEdgeShr : RegionVar → RegionVar → IProp GF}
    {pipeChildTys : RegionVar → List DataTy}
    {noPureShr : Bool}
    {a : NestedCallRsArgs}
    (hne : a.nestedInner = nestedInnerRegionsOf a.fd.regions (a.fd.params.map Prod.snd) a.fd.retTy)
    (hoe : a.outerOf = outerRegionsOfInnerTys (a.fd.params.map Prod.snd) a.fd.retTy)
    (hndR : a.fd.regions.Nodup)
    (hndNI : a.nestedInner.Nodup)
    (hlenA : a.absIds.length = a.fd.regions.length)
    (hlenP : a.pipeIds.length = a.nestedInner.length)
    (hnd_ids : (a.absIds ++ a.pipeIds).Nodup)
    (hws2 : wellShapedNested2Sig a.fd.regions (a.fd.params.map Prod.snd) a.fd.retTy = Bool.true)
    (hret_child : retNestedChildMatchesErase a.fd.regions (a.fd.params.map Prod.snd) a.fd.retTy = Bool.true)
    (hret_regs : ∀ ρ ∈ a.fd.retTy.nonStaticRegions, ρ ∈ a.fd.regions)
    (hnoStaticReg : a.fd.regions.contains staticRegion = Bool.false)
    (hA_in_vals_mk : ∀ r ∈ a.fd.regions, (a.A_in r).1 = a.A_in_dir r ++ a.A_in_nest r)
    (hL_in_mk : ∀ r ∈ a.fd.regions, ∀ p ∈ (a.A_in_dir r).flatMap activeBorrowMutTys, a.L' p.1 = a.L p.1)
    (hL_pipe_in : ∀ r ∈ a.nestedInner,
      ∀ p ∈ a.P_in r, ∀ ℓ τ, p = .pendingProjLoans ℓ τ [r] → a.L' ℓ = a.L ℓ)
    (hL_inShrs : ∀ x ∈ a.inShrs, a.L' x.2.1 = a.L x.2.1)
    (hno_triples_in_mk : ∀ r ∈ a.fd.regions, ∀ w ∈ a.A_in_dir r ++ a.A_in_nest r, ∀ ℓs p ℓ, ¬ valShrTriples w ℓs p ℓ)
    (hbor_fa_mk : ∀ r ∈ a.fd.regions,
      List.Forall₂ (fun kp sl => kp.1 = a.L sl.1 ∧ kp.2 = sl.2)
        (a.borrowsOutOf r) ((a.A_in_dir r).flatMap activeBorrowMutTys))
    (hpipe_slots_mk : ∀ r ∈ a.fd.regions,
      ((a.fd.params.zip a.arg_llbcs).flatMap fun q => llbcNestedPendingLoansAt r q.1.2 q.2) =
        (a.P_in r).filterMap (fun p => match p with | .pendingProjLoans ℓ τ_in _ => some (a.L ℓ, τ_in) | _ => none) ∧
      (∀ p ∈ a.P_in r, ∃ ℓ τ_in, p = .pendingProjLoans ℓ τ_in [r]))
    (hb : RetOutBundleNested a.fd.retTy a.v_out a.A_out a.P_out a.v_ret_llbc a.hv_ret a.shrRets a.muts a.shrs a.syms a.symBs)
    (hmut_reg : ∀ m ∈ a.muts, m.ρ ∈ a.fd.retTy.allRegions)
    (hperm_all : (a.allShrs.filter (·.1 != staticRegion)).Perm (a.inShrs.map (fun x => (x.1, a.L x.2.1, x.2.2)) ++ a.symShrs))
    (hpure : LeanDev.ITree.Iris.pureShrM GF Eff = Bool.true → noPureShr = Bool.false → (!a.fd.emitBack && !a.fd.hasNonStaticMutSignature) = Bool.true)
    (hback :
      ∀ entry ∈ pairRegionsWithNestedBacks a.fd.regions a.nestedInner backHVs,
        let aid_m := lookupRegionAbsId? (a.absIds.zip a.fd.regions) entry.1 |>.getD 0
        let aid_p := lookupRegionAbsId? (a.pipeIds.zip a.nestedInner) entry.1 |>.getD 0
        if entry.2.1 then
          match entry.2.2 with
          | [bp, bm] =>
            let A_m : RegionAbs := ⟨aid_m, [entry.1], (a.A_in entry.1).1 ++ (a.A_out entry.1).1,
              (a.A_in entry.1).2 ++ (a.A_out entry.1).2, [aid_p], [], noPureShr⟩
            let srcTys := a.fd.mainOutDataTysAt entry.1
            let tgtTys := A_m.allOutSlotData.map Prod.snd
            ρ_abs.getBack aid_p = some bp ∧
            ρ_abs.getBack aid_m = some
              (if srcTys == tgtTys then bm else wrapNestedMainBack srcTys tgtTys bm)
          | _ => False
        else
          match entry.2.2 with
          | [bm] => ρ_abs.getBack aid_m = some bm
          | _ => False)
    (hctx_resBor_pipe : ∀ r ∈ a.nestedInner,
      ∀ p ∈ a.P_in r, ∀ ℓ τ, p = .pendingProjLoans ℓ τ [r] → ctx'.resBor ℓ = resBor (a.L' ℓ))
    (hctx_resLoan : ∀ m ∈ a.muts, ctx'.resLoan m.ℓ_out = resLoan m.ℓ_pl)
    (hctx_cons_pipe : ∀ r ∈ a.nestedInner,
      ctx'.consumers (lookupRegionAbsId? (a.pipeIds.zip a.nestedInner) r |>.getD 0) =
        [lookupRegionAbsId? (a.absIds.zip a.fd.regions) r |>.getD 0])
    (hctx_rem_pipe : ∀ r ∈ a.nestedInner,
      ∀ v, ctx'.remAbs (lookupRegionAbsId? (a.pipeIds.zip a.nestedInner) r |>.getD 0)
        (lookupRegionAbsId? (a.absIds.zip a.fd.regions) r |>.getD 0) v = remAbs r v)
    (hctx_remShr_pipe : ∀ r ∈ a.nestedInner,
      ctx'.remAbsShr (lookupRegionAbsId? (a.pipeIds.zip a.nestedInner) r |>.getD 0)
        (lookupRegionAbsId? (a.absIds.zip a.fd.regions) r |>.getD 0) = remAbsShr r)
    (hctx_remShr_outer : ∀ ρ' ∈ a.fd.regions, ¬ a.nestedInner.contains ρ' = Bool.true →
      ∀ ρ_in ∈ a.nestedInner, (a.outerOf ρ_in).contains ρ' = Bool.true →
        ctx'.remAbsShr (lookupRegionAbsId? (a.absIds.zip a.fd.regions) ρ' |>.getD 0)
          (lookupRegionAbsId? (a.pipeIds.zip a.nestedInner) ρ_in |>.getD 0) =
          outerChildEdgeShr ρ' ρ_in)
    (hctx_cons_outer : ∀ ρ' ∈ a.fd.regions, ¬ a.nestedInner.contains ρ' = Bool.true →
      ctx'.consumers (lookupRegionAbsId? (a.absIds.zip a.fd.regions) ρ' |>.getD 0) =
        (a.nestedInner.filter (fun ρ_in => (a.outerOf ρ_in).contains ρ')).map
          fun ρ_in => lookupRegionAbsId? (a.pipeIds.zip a.nestedInner) ρ_in |>.getD 0)
    (hctx_edge_outer : ∀ ρ' ∈ a.fd.regions, ¬ a.nestedInner.contains ρ' = Bool.true →
      ∀ ρ_in ∈ a.nestedInner, (a.outerOf ρ_in).contains ρ' = Bool.true →
        ctx'.edgeChildTys (lookupRegionAbsId? (a.absIds.zip a.fd.regions) ρ' |>.getD 0)
          (lookupRegionAbsId? (a.pipeIds.zip a.nestedInner) ρ_in |>.getD 0) =
          a.fd.outerEdgeDataTysAt ρ' ρ_in)
    (hctx_edge_pipe : ∀ r ∈ a.nestedInner,
      ctx'.edgeChildTys (lookupRegionAbsId? (a.pipeIds.zip a.nestedInner) r |>.getD 0)
        (lookupRegionAbsId? (a.absIds.zip a.fd.regions) r |>.getD 0) = a.fd.remSlotTysFor r)
    (hctx_slot : ∀ r ∈ a.nestedInner,
      ∀ idx (hi : idx < (a.muts.filter (fun m => isNestedMutSlot m.τ && m.τ.containsRegion r)).length),
        let m := (a.muts.filter (fun m => isNestedMutSlot m.τ && m.τ.containsRegion r))[idx]
        ctx'.loanChildSlot? m.ℓ_out =
          some (SlotKey.childOut (lookupRegionAbsId? (a.absIds.zip a.fd.regions) m.ρ |>.getD 0)
            (lookupRegionAbsId? (a.pipeIds.zip a.nestedInner) r |>.getD 0) idx))
    (hreq_pipe : ∀ r ∈ a.nestedInner,
      fracsReq' (lookupRegionAbsId? (a.pipeIds.zip a.nestedInner) r |>.getD 0) = FracMap.empty)
    (hout_pipe : ∀ r ∈ a.nestedInner,
      fracsOut' (lookupRegionAbsId? (a.pipeIds.zip a.nestedInner) r |>.getD 0) = FracMap.empty)
    {newEdges : List (HandoffEdge GF)}
    (hnewEdges : newEdges =
      (a.fd.regions.filter (fun ρ' => !a.nestedInner.contains ρ')).flatMap fun ρ' =>
        (a.nestedInner.filter (fun ρ_in => (a.outerOf ρ_in).contains ρ')).map fun ρ_in =>
          ⟨(lookupRegionAbsId? (a.absIds.zip a.fd.regions) ρ').getD 0,
           (lookupRegionAbsId? (a.pipeIds.zip a.nestedInner) ρ_in).getD 0,
           outerChildEdge ρ' ρ_in, iprop(emp)⟩) :
    ∀ r ∈ a.fd.regions, a.nestedInner.contains r = Bool.true → ∀ bp bm,
      (r, Bool.true, [bp, bm]) ∈ pairRegionsWithNestedBacks a.fd.regions a.nestedInner backHVs →
      let aid_p := (lookupRegionAbsId? (a.pipeIds.zip a.nestedInner) r).getD 0
      let aid_m := (lookupRegionAbsId? (a.absIds.zip a.fd.regions) r).getD 0
      let waits := (a.outerOf r).filterMap (lookupRegionAbsId? (a.absIds.zip a.fd.regions))
      let A_p : RegionAbs := ⟨aid_p, [r], [], a.P_in r ++ a.P_out r, waits, [(aid_m, pipeChildTys r)], noPureShr⟩
      nestedPipeEntry γt E resBor resLoan remAbs outerChildEdge remAbsShr outerChildEdgeShr a r bp ⊢
        OwnAbsEntryNested γt E a.L' a.S' a.S_sym' ρ_abs ctx'
          (fracsReq' aid_p) (fracsOut' aid_p) A_p
          (edgesExtraOuts newEdges aid_p) (edgesExtraIns newEdges aid_p)
          (edgesExtraShrOuts newEdges aid_p) (edgesExtraShrIns newEdges aid_p) := by
  have hpe := mkNested_pure_edges_aux (GF := GF) (ctx' := ctx') (outerChildEdge := outerChildEdge) (a := a)
      (newEdges := newEdges) hnewEdges
      hne hoe hndR hndNI hlenA hlenP hnd_ids hws2 hret_child hret_regs
      hA_in_vals_mk hL_in_mk hL_inShrs hno_triples_in_mk hbor_fa_mk
      hb hperm_all hctx_cons_pipe hctx_cons_outer hctx_edge_outer hctx_edge_pipe
  exact mkNested_pipe_br_aux (GF := GF) (γt := γt) (E := E) (ctx' := ctx')
      (fracsReq' := fracsReq') (fracsOut' := fracsOut') (backHVs := backHVs)
      (ρ_abs := ρ_abs) (resBor := resBor) (resLoan := resLoan) (remAbs := remAbs)
      (outerChildEdge := outerChildEdge) (remAbsShr := remAbsShr) (outerChildEdgeShr := outerChildEdgeShr)
      (pipeChildTys := pipeChildTys) (noPureShr := noPureShr) (a := a)
      hne hoe hndR hlenA hws2 hret_child hret_regs hnoStaticReg hpe.2.2.2.2.2.2.2.2.2.2.2.2.1 hpe.2.1 hL_pipe_in
      hpipe_slots_mk
      hb hmut_reg hpe.2.2.2.2.2.2.2.2.2.1 hpe.2.2.2.2.2.2.2.2.2.2.1 hpure hback hctx_resBor_pipe hctx_resLoan
      hctx_cons_pipe hctx_rem_pipe hctx_remShr_pipe hctx_remShr_outer hctx_edge_outer
      hpe.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hctx_slot hreq_pipe hout_pipe
      (newEdges := newEdges) hpe.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.1 hpe.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem mkNested_rs_body_mainNest_br
    {γt : LLBC.ThreadId} {E : CoPset}
    {ctx' : NestedResCtx GF}
    {fracsReq' fracsOut' : AbsId → FracMap}
    {backHVs : List (BackClosure Eff)} {ρ_abs : SemEnv Eff}
    {outerChildEdge : RegionVar → RegionVar → List DataVal → IProp GF}
    {remAbs : RegionVar → List DataVal → IProp GF}
    {remAbsShr : RegionVar → IProp GF}
    {noPureShr : Bool}
    {a : NestedCallRsArgs}
    (hne : a.nestedInner = nestedInnerRegionsOf a.fd.regions (a.fd.params.map Prod.snd) a.fd.retTy)
    (hoe : a.outerOf = outerRegionsOfInnerTys (a.fd.params.map Prod.snd) a.fd.retTy)
    (hsrcTys : ∀ r ∈ a.fd.regions,
      a.fd.mainOutDataTysAt r =
        (a.borrowsOutOf r).map (fun kp => eraseTyData kp.2) ++
        (a.projMutOutDirOf r ++ a.projMutOutNestOf r).map (fun q => giveBackDataTy [r] q.1))
    (hndR : a.fd.regions.Nodup)
    (hndNI : a.nestedInner.Nodup)
    (hlenA : a.absIds.length = a.fd.regions.length)
    (hlenP : a.pipeIds.length = a.nestedInner.length)
    (hnd_ids : (a.absIds ++ a.pipeIds).Nodup)
    (hws2 : wellShapedNested2Sig a.fd.regions (a.fd.params.map Prod.snd) a.fd.retTy = Bool.true)
    (hret_child : retNestedChildMatchesErase a.fd.regions (a.fd.params.map Prod.snd) a.fd.retTy = Bool.true)
    (hret_regs : ∀ ρ ∈ a.fd.retTy.nonStaticRegions, ρ ∈ a.fd.regions)
    (hnoStaticReg : a.fd.regions.contains staticRegion = Bool.false)
    (hA_in_vals_mk : ∀ r ∈ a.fd.regions, (a.A_in r).1 = a.A_in_dir r ++ a.A_in_nest r)
    (hL_in_mk : ∀ r ∈ a.fd.regions, ∀ p ∈ (a.A_in_dir r).flatMap activeBorrowMutTys, a.L' p.1 = a.L p.1)
    (hL_nest_mk : ∀ r ∈ a.fd.regions, ∀ p ∈ (a.A_in_nest r).flatMap activeBorrowMutTys, a.L' p.1 = a.L p.1)
    (hL_inShrs : ∀ x ∈ a.inShrs, a.L' x.2.1 = a.L x.2.1)
    (hno_pl_in_mk : ∀ r ∈ a.fd.regions, ∀ p ∈ (a.A_in r).2, p.isProjLoans = Bool.false ∧ p.isPending = Bool.false)
    (hin_loans_nil_mk : ∀ r ∈ a.fd.regions, ∀ w ∈ a.A_in_dir r ++ a.A_in_nest r, activeLoanMutTys w = [])
    (hno_triples_in_mk : ∀ r ∈ a.fd.regions, ∀ w ∈ a.A_in_dir r ++ a.A_in_nest r, ∀ ℓs p ℓ, ¬ valShrTriples w ℓs p ℓ)
    (hbor_fa_mk : ∀ r ∈ a.fd.regions,
      List.Forall₂ (fun kp sl => kp.1 = a.L sl.1 ∧ kp.2 = sl.2)
        (a.borrowsOutOf r) ((a.A_in_dir r).flatMap activeBorrowMutTys))
    (hmain_slots_mk : ∀ r ∈ a.fd.regions,
      a.projMutOutNestOf r = a.projMutOutNestConcOf r ++ a.projMutOutNestSymOf r ∧
      TyFlattenTargetMatchList r ((a.projMutOutNestConcOf r).map Prod.fst)
        (((a.A_in_nest r).flatMap activeBorrowMutTys).map fun p => eraseTyData p.2) ∧
      (∀ p ∈ (a.A_in_nest r).flatMap activeBorrowMutTys, isNestedMutSlot p.2 = Bool.false) ∧
      TyFlattenTargetMatchList r ((a.projMutOutDirOf r ++ a.projMutOutNestSymOf r).map Prod.fst)
        (((a.A_in r).2.filterMap AbsProj.projBorrowsSlotData?).map Prod.snd))
    (hnest_prep_mk : ∀ r ∈ a.nestedInner,
      (∀ p ∈ a.loansInOf r, isNestedMutSlot p.2 = Bool.false) ∧
      (∀ kp ∈ a.borrowsOutOf r, isNestedMutSlot kp.2 = Bool.false) ∧
      (a.projMutOutDirOf r = [] ∨ a.projMutOutNestConcOf r ++ a.projMutOutNestSymOf r = []) ∧
      (a.projMutInDirOf r = [] ∨ a.projMutInNestOf r = []))
    (hin_bsr_mk : ∀ r ℓ, ((a.A_in_dir r ++ a.A_in_nest r).any (Val.containsTopBorrowShrRes ℓ)) = Bool.true ↔
      ∃ x ∈ a.inShrs, x.1 = r ∧ x.2.1 = ℓ)
    (hb : RetOutBundleNested a.fd.retTy a.v_out a.A_out a.P_out a.v_ret_llbc a.hv_ret a.shrRets a.muts a.shrs a.syms a.symBs)
    (hmut_L : ∀ m ∈ a.muts, a.L' m.ℓ_out = m.ℓ_pl)
    (hshr_L : ∀ e ∈ a.shrs, a.L' e.ℓ_out = e.ℓ_pl)
    (hS_shrs : ∀ e ∈ a.shrs, a.S' e.ℓ_out = some (e.u_pl, e.hv))
    (hS_in : ∀ x ∈ a.inShrs, ∃ hv, a.S' x.2.1 = some (x.2.2.2, hv))
    (hS_sym_old : ∀ σ r_old, a.S_sym σ = some r_old → a.S_sym' σ = some r_old)
    (hperm_all : (a.allShrs.filter (·.1 != staticRegion)).Perm (a.inShrs.map (fun x => (x.1, a.L x.2.1, x.2.2)) ++ a.symShrs))
    (hpure : LeanDev.ITree.Iris.pureShrM GF Eff = Bool.true → noPureShr = Bool.false → (!a.fd.emitBack && !a.fd.hasNonStaticMutSignature) = Bool.true)
    (hback :
      ∀ entry ∈ pairRegionsWithNestedBacks a.fd.regions a.nestedInner backHVs,
        let aid_m := lookupRegionAbsId? (a.absIds.zip a.fd.regions) entry.1 |>.getD 0
        let aid_p := lookupRegionAbsId? (a.pipeIds.zip a.nestedInner) entry.1 |>.getD 0
        if entry.2.1 then
          match entry.2.2 with
          | [bp, bm] =>
            let A_m : RegionAbs := ⟨aid_m, [entry.1], (a.A_in entry.1).1 ++ (a.A_out entry.1).1,
              (a.A_in entry.1).2 ++ (a.A_out entry.1).2, [aid_p], [], noPureShr⟩
            let srcTys := a.fd.mainOutDataTysAt entry.1
            let tgtTys := A_m.allOutSlotData.map Prod.snd
            ρ_abs.getBack aid_p = some bp ∧
            ρ_abs.getBack aid_m = some
              (if srcTys == tgtTys then bm else wrapNestedMainBack srcTys tgtTys bm)
          | _ => False
        else
          match entry.2.2 with
          | [bm] => ρ_abs.getBack aid_m = some bm
          | _ => False)
    (hctx_cons_pipe : ∀ r ∈ a.nestedInner,
      ctx'.consumers (lookupRegionAbsId? (a.pipeIds.zip a.nestedInner) r |>.getD 0) =
        [lookupRegionAbsId? (a.absIds.zip a.fd.regions) r |>.getD 0])
    (hctx_rem_pipe : ∀ r ∈ a.nestedInner,
      ∀ v, ctx'.remAbs (lookupRegionAbsId? (a.pipeIds.zip a.nestedInner) r |>.getD 0)
        (lookupRegionAbsId? (a.absIds.zip a.fd.regions) r |>.getD 0) v = remAbs r v)
    (hctx_remShr_pipe : ∀ r ∈ a.nestedInner,
      ctx'.remAbsShr (lookupRegionAbsId? (a.pipeIds.zip a.nestedInner) r |>.getD 0)
        (lookupRegionAbsId? (a.absIds.zip a.fd.regions) r |>.getD 0) = remAbsShr r)
    (hctx_cons_outer : ∀ ρ' ∈ a.fd.regions, ¬ a.nestedInner.contains ρ' = Bool.true →
      ctx'.consumers (lookupRegionAbsId? (a.absIds.zip a.fd.regions) ρ' |>.getD 0) =
        (a.nestedInner.filter (fun ρ_in => (a.outerOf ρ_in).contains ρ')).map
          fun ρ_in => lookupRegionAbsId? (a.pipeIds.zip a.nestedInner) ρ_in |>.getD 0)
    (hctx_cons_main_in : ∀ r ∈ a.nestedInner,
      ctx'.consumers (lookupRegionAbsId? (a.absIds.zip a.fd.regions) r |>.getD 0) = [])
    (hctx_edge_outer : ∀ ρ' ∈ a.fd.regions, ¬ a.nestedInner.contains ρ' = Bool.true →
      ∀ ρ_in ∈ a.nestedInner, (a.outerOf ρ_in).contains ρ' = Bool.true →
        ctx'.edgeChildTys (lookupRegionAbsId? (a.absIds.zip a.fd.regions) ρ' |>.getD 0)
          (lookupRegionAbsId? (a.pipeIds.zip a.nestedInner) ρ_in |>.getD 0) =
          a.fd.outerEdgeDataTysAt ρ' ρ_in)
    (hctx_child_main_in : ∀ r ∈ a.nestedInner,
      ctx'.childTys (lookupRegionAbsId? (a.absIds.zip a.fd.regions) r |>.getD 0) = [])
    (hctx_edge_pipe : ∀ r ∈ a.nestedInner,
      ctx'.edgeChildTys (lookupRegionAbsId? (a.pipeIds.zip a.nestedInner) r |>.getD 0)
        (lookupRegionAbsId? (a.absIds.zip a.fd.regions) r |>.getD 0) = a.fd.remSlotTysFor r)
    (hreq_main : ∀ r ∈ a.fd.regions,
      fracsReq' (lookupRegionAbsId? (a.absIds.zip a.fd.regions) r |>.getD 0) =
        shrFoldNested ((a.shrs.filter (fun e => e.ρ == r)).map fun e => (e.ρ, e.ℓ_out, e.q, e.u_pl)))
    (hout_main : ∀ r ∈ a.fd.regions,
      fracsOut' (lookupRegionAbsId? (a.absIds.zip a.fd.regions) r |>.getD 0) =
        shrFoldNested (a.inShrs.filter (fun x => x.1 == r)))
    (harg_pm_nest : ∀ r ∈ a.fd.regions, ∀ hvs, hvs.length = (a.projMutOutNestConcOf r).length →
      concreteProjMut (GF := GF) γt r (a.projMutOutNestConcOf r) hvs ⊢
        absMutBorrowOutputsNested (GF := GF) γt a.L ctx'
          ((a.A_in_nest r).flatMap activeBorrowMutTys)
          (flattenDataValsToTys
            ((a.projMutOutNestConcOf r).map fun q => giveBackDataTy [r] q.1)
            (((a.A_in_nest r).flatMap activeBorrowMutTys).map fun p => eraseTyData p.2) hvs))
    (harg_pm_out : ∀ r ∈ a.fd.regions, ∀ hvs, hvs.length = (a.projMutOutDirOf r ++ a.projMutOutNestSymOf r).length →
      concreteProjMut (GF := GF) γt r (a.projMutOutDirOf r ++ a.projMutOutNestSymOf r) hvs ⊢
        absProjMutOutputs (GF := GF) γt a.S_sym (a.A_in r).2
          (flattenDataValsToTys
            ((a.projMutOutDirOf r ++ a.projMutOutNestSymOf r).map fun q => giveBackDataTy [r] q.1)
            (((a.A_in r).2.filterMap AbsProj.projBorrowsSlotData?).map Prod.snd) hvs))
    (harg_ps_out : ∀ r, rawShrTokBag (GF := GF) γt (shrTokAt r a.symShrs) ∗
      concreteProjShr γt r (a.projShrOutDirOf r ++ a.projShrOutNestOf r) ⊢
      absProjShrOutputs γt a.S_sym (a.A_in r).2)
    (hret_pm_in : ∀ r, (a.projMutInDirOf r = [] ∨ a.projMutInNestOf r = []) →
      ∀ hvs, hvs.length = (a.projMutInDirOf r ++ a.projMutInNestOf r).length →
      absProjMutInputs (GF := GF) γt a.S_sym' (a.A_out r).2 hvs ⊢
        concreteProjMut γt r (a.projMutInDirOf r ++ a.projMutInNestOf r) hvs)
    (hret_ps_in : ∀ r, absProjShrInputs (GF := GF) γt a.S_sym' (a.A_out r).2 ⊢
      rawShrTokBag (GF := GF) γt (shrTokAt r (a.symBs.flatMap RetSymBLeafN.shrRets)) ∗
        concreteProjShr γt r (a.projShrInDirOf r ++ a.projShrInNestOf r))
    (ha_loansIn : ∀ r, a.loansInOf r = llbcLoansAt r a.fd.retTy a.v_ret_llbc)
    (ha_projMutIn : ∀ r, a.projMutInDirOf r ++ a.projMutInNestOf r =
      llbcMutProjSlotsAt r a.fd.retTy a.v_ret_llbc ++ llbcNestedRetMutProjSlotsAt r a.fd.retTy a.v_ret_llbc)
    {newEdges : List (HandoffEdge GF)}
    (hnewEdges : newEdges =
      (a.fd.regions.filter (fun ρ' => !a.nestedInner.contains ρ')).flatMap fun ρ' =>
        (a.nestedInner.filter (fun ρ_in => (a.outerOf ρ_in).contains ρ')).map fun ρ_in =>
          ⟨(lookupRegionAbsId? (a.absIds.zip a.fd.regions) ρ').getD 0,
           (lookupRegionAbsId? (a.pipeIds.zip a.nestedInner) ρ_in).getD 0,
           outerChildEdge ρ' ρ_in, iprop(emp)⟩) :
    ∀ r ∈ a.fd.regions, a.nestedInner.contains r = Bool.true → ∀ bp bm,
      (r, Bool.true, [bp, bm]) ∈ pairRegionsWithNestedBacks a.fd.regions a.nestedInner backHVs →
      let aid_p := (lookupRegionAbsId? (a.pipeIds.zip a.nestedInner) r).getD 0
      let aid_m := (lookupRegionAbsId? (a.absIds.zip a.fd.regions) r).getD 0
      let A_m : RegionAbs := ⟨aid_m, [r], (a.A_in r).1 ++ (a.A_out r).1, (a.A_in r).2 ++ (a.A_out r).2, [aid_p], [], noPureShr⟩
      nestedMainNestEntry γt E remAbs remAbsShr a r bm ⊢
        OwnAbsEntryNested γt E a.L' a.S' a.S_sym' ρ_abs ctx'
          (fracsReq' aid_m) (fracsOut' aid_m) A_m
          (edgesExtraOuts newEdges aid_m) (edgesExtraIns newEdges aid_m)
          (edgesExtraShrOuts newEdges aid_m) (edgesExtraShrIns newEdges aid_m) := by
  have hpe := mkNested_pure_edges_aux (GF := GF) (ctx' := ctx') (outerChildEdge := outerChildEdge) (a := a)
      (newEdges := newEdges) hnewEdges
      hne hoe hndR hndNI hlenA hlenP hnd_ids hws2 hret_child hret_regs
      hA_in_vals_mk hL_in_mk hL_inShrs hno_triples_in_mk hbor_fa_mk
      hb hperm_all hctx_cons_pipe hctx_cons_outer hctx_edge_outer hctx_edge_pipe
  exact mkNested_mainNest_br_aux (GF := GF) (γt := γt) (E := E) (ctx' := ctx')
      (fracsReq' := fracsReq') (fracsOut' := fracsOut') (backHVs := backHVs)
      (ρ_abs := ρ_abs) (remAbs := remAbs) (remAbsShr := remAbsShr) (noPureShr := noPureShr) (a := a)
      hsrcTys hA_in_vals_mk hL_nest_mk hno_pl_in_mk hin_loans_nil_mk
      hmain_slots_mk hnest_prep_mk hin_bsr_mk
      hb hmut_L hshr_L hS_shrs hS_in hS_sym_old hnoStaticReg hpure hback
      hpe.2.2.1 hpe.2.2.2.1 hpe.2.2.2.2.1 hpe.2.2.2.2.2.1 hpe.2.2.2.2.2.2.1
      hpe.2.2.2.2.2.2.2.1 hpe.2.2.2.2.2.2.2.2.1 hpe.2.2.2.2.2.2.2.2.2.2.2.1
      hctx_rem_pipe hctx_remShr_pipe hctx_cons_main_in hctx_child_main_in hctx_edge_pipe
      hreq_main hout_main harg_pm_nest harg_pm_out harg_ps_out hret_pm_in hret_ps_in
      (newEdges := newEdges) hpe.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2
      hpe.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hpe.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ha_loansIn ha_projMutIn

private theorem mkNested_rs_body_mainOut_br
    {γt : LLBC.ThreadId} {E : CoPset}
    {ctx' : NestedResCtx GF}
    {fracsReq' fracsOut' : AbsId → FracMap}
    {backHVs : List (BackClosure Eff)} {ρ_abs : SemEnv Eff}
    {resBor : LLBC.Loan → LLBC.Val → ShrList → IProp GF}
    {resLoan : LLBC.Loan → LLBC.Val → ShrList → DataVal → IProp GF}
    {outerChildEdge : RegionVar → RegionVar → List DataVal → IProp GF}
    {outerChildEdgeShr : RegionVar → RegionVar → IProp GF}
    {outerEdgeTys : RegionVar → RegionVar → List DataTy}
    {noPureShr : Bool}
    {a : NestedCallRsArgs}
    (ha_projMutOutDir : ∀ r, a.projMutOutDirOf r =
      (a.fd.params.zip a.arg_llbcs).flatMap fun q => llbcMutProjSlotsAt r q.1.2 q.2)
    (hne : a.nestedInner = nestedInnerRegionsOf a.fd.regions (a.fd.params.map Prod.snd) a.fd.retTy)
    (hoe : a.outerOf = outerRegionsOfInnerTys (a.fd.params.map Prod.snd) a.fd.retTy)
    (hndR : a.fd.regions.Nodup)
    (hndNI : a.nestedInner.Nodup)
    (hlenA : a.absIds.length = a.fd.regions.length)
    (hlenP : a.pipeIds.length = a.nestedInner.length)
    (hnd_ids : (a.absIds ++ a.pipeIds).Nodup)
    (hws2 : wellShapedNested2Sig a.fd.regions (a.fd.params.map Prod.snd) a.fd.retTy = Bool.true)
    (hret_child : retNestedChildMatchesErase a.fd.regions (a.fd.params.map Prod.snd) a.fd.retTy = Bool.true)
    (hret_regs : ∀ ρ ∈ a.fd.retTy.nonStaticRegions, ρ ∈ a.fd.regions)
    (hnoStaticReg : a.fd.regions.contains staticRegion = Bool.false)
    (hA_in_vals_mk : ∀ r ∈ a.fd.regions, (a.A_in r).1 = a.A_in_dir r ++ a.A_in_nest r)
    (hL_in_mk : ∀ r ∈ a.fd.regions, ∀ p ∈ (a.A_in_dir r).flatMap activeBorrowMutTys, a.L' p.1 = a.L p.1)
    (hL_inShrs : ∀ x ∈ a.inShrs, a.L' x.2.1 = a.L x.2.1)
    (hno_pl_in_mk : ∀ r ∈ a.fd.regions, ∀ p ∈ (a.A_in r).2, p.isProjLoans = Bool.false ∧ p.isPending = Bool.false)
    (hin_loans_nil_mk : ∀ r ∈ a.fd.regions, ∀ w ∈ a.A_in_dir r ++ a.A_in_nest r, activeLoanMutTys w = [])
    (hno_triples_in_mk : ∀ r ∈ a.fd.regions, ∀ w ∈ a.A_in_dir r ++ a.A_in_nest r, ∀ ℓs p ℓ, ¬ valShrTriples w ℓs p ℓ)
    (hbor_fa_mk : ∀ r ∈ a.fd.regions,
      List.Forall₂ (fun kp sl => kp.1 = a.L sl.1 ∧ kp.2 = sl.2)
        (a.borrowsOutOf r) ((a.A_in_dir r).flatMap activeBorrowMutTys))
    (hfm_sym_mk : ∀ r ∈ a.fd.regions,
      TyFlattenTargetMatchList r ((a.projMutOutDirOf r ++ a.projMutOutNestSymOf r).map Prod.fst)
        (((a.A_in r).2.filterMap AbsProj.projBorrowsSlotData?).map Prod.snd))
    (hout_prep_mk : ∀ r ∈ a.fd.regions, a.nestedInner.contains r = Bool.false →
      (a.A_in_nest r).flatMap activeBorrowMutTys = [] ∧
      a.projMutOutNestSymOf r = [] ∧ a.projMutInNestOf r = [] ∧
      a.projShrInNestOf r = [] ∧ a.projShrOutNestOf r = [])
    (hin_bsr_mk : ∀ r ℓ, ((a.A_in_dir r ++ a.A_in_nest r).any (Val.containsTopBorrowShrRes ℓ)) = Bool.true ↔
      ∃ x ∈ a.inShrs, x.1 = r ∧ x.2.1 = ℓ)
    (hb : RetOutBundleNested a.fd.retTy a.v_out a.A_out a.P_out a.v_ret_llbc a.hv_ret a.shrRets a.muts a.shrs a.syms a.symBs)
    (hmut_L : ∀ m ∈ a.muts, a.L' m.ℓ_out = m.ℓ_pl)
    (hshr_L : ∀ e ∈ a.shrs, a.L' e.ℓ_out = e.ℓ_pl)
    (hS_shrs : ∀ e ∈ a.shrs, a.S' e.ℓ_out = some (e.u_pl, e.hv))
    (hS_in : ∀ x ∈ a.inShrs, ∃ hv, a.S' x.2.1 = some (x.2.2.2, hv))
    (hS_sym_old : ∀ σ r_old, a.S_sym σ = some r_old → a.S_sym' σ = some r_old)
    (hperm_all : (a.allShrs.filter (·.1 != staticRegion)).Perm (a.inShrs.map (fun x => (x.1, a.L x.2.1, x.2.2)) ++ a.symShrs))
    (hpure : LeanDev.ITree.Iris.pureShrM GF Eff = Bool.true → noPureShr = Bool.false → (!a.fd.emitBack && !a.fd.hasNonStaticMutSignature) = Bool.true)
    (hback :
      ∀ entry ∈ pairRegionsWithNestedBacks a.fd.regions a.nestedInner backHVs,
        let aid_m := lookupRegionAbsId? (a.absIds.zip a.fd.regions) entry.1 |>.getD 0
        let aid_p := lookupRegionAbsId? (a.pipeIds.zip a.nestedInner) entry.1 |>.getD 0
        if entry.2.1 then
          match entry.2.2 with
          | [bp, bm] =>
            let A_m : RegionAbs := ⟨aid_m, [entry.1], (a.A_in entry.1).1 ++ (a.A_out entry.1).1,
              (a.A_in entry.1).2 ++ (a.A_out entry.1).2, [aid_p], [], noPureShr⟩
            let srcTys := a.fd.mainOutDataTysAt entry.1
            let tgtTys := A_m.allOutSlotData.map Prod.snd
            ρ_abs.getBack aid_p = some bp ∧
            ρ_abs.getBack aid_m = some
              (if srcTys == tgtTys then bm else wrapNestedMainBack srcTys tgtTys bm)
          | _ => False
        else
          match entry.2.2 with
          | [bm] => ρ_abs.getBack aid_m = some bm
          | _ => False)
    (hctx_resBor_dir : ∀ r ∈ a.fd.regions, ∀ p ∈ (a.A_in_dir r).flatMap activeBorrowMutTys,
      isNestedMutSlot p.2 = Bool.true → ctx'.resBor p.1 = resBor (a.L' p.1))
    (hctx_resLoan : ∀ m ∈ a.muts, ctx'.resLoan m.ℓ_out = resLoan m.ℓ_pl)
    (hctx_cons_pipe : ∀ r ∈ a.nestedInner,
      ctx'.consumers (lookupRegionAbsId? (a.pipeIds.zip a.nestedInner) r |>.getD 0) =
        [lookupRegionAbsId? (a.absIds.zip a.fd.regions) r |>.getD 0])
    (hctx_rem_main : ∀ r ∈ a.fd.regions, ∀ cid v,
      ctx'.remAbs (lookupRegionAbsId? (a.absIds.zip a.fd.regions) r |>.getD 0) cid v = iprop(emp))
    (hctx_remShr_outer : ∀ ρ' ∈ a.fd.regions, ¬ a.nestedInner.contains ρ' = Bool.true →
      ∀ ρ_in ∈ a.nestedInner, (a.outerOf ρ_in).contains ρ' = Bool.true →
        ctx'.remAbsShr (lookupRegionAbsId? (a.absIds.zip a.fd.regions) ρ' |>.getD 0)
          (lookupRegionAbsId? (a.pipeIds.zip a.nestedInner) ρ_in |>.getD 0) =
          outerChildEdgeShr ρ' ρ_in)
    (hctx_cons_outer : ∀ ρ' ∈ a.fd.regions, ¬ a.nestedInner.contains ρ' = Bool.true →
      ctx'.consumers (lookupRegionAbsId? (a.absIds.zip a.fd.regions) ρ' |>.getD 0) =
        (a.nestedInner.filter (fun ρ_in => (a.outerOf ρ_in).contains ρ')).map
          fun ρ_in => lookupRegionAbsId? (a.pipeIds.zip a.nestedInner) ρ_in |>.getD 0)
    (hctx_edge_outer : ∀ ρ' ∈ a.fd.regions, ¬ a.nestedInner.contains ρ' = Bool.true →
      ∀ ρ_in ∈ a.nestedInner, (a.outerOf ρ_in).contains ρ' = Bool.true →
        ctx'.edgeChildTys (lookupRegionAbsId? (a.absIds.zip a.fd.regions) ρ' |>.getD 0)
          (lookupRegionAbsId? (a.pipeIds.zip a.nestedInner) ρ_in |>.getD 0) =
          a.fd.outerEdgeDataTysAt ρ' ρ_in)
    (hctx_edge_pipe : ∀ r ∈ a.nestedInner,
      ctx'.edgeChildTys (lookupRegionAbsId? (a.pipeIds.zip a.nestedInner) r |>.getD 0)
        (lookupRegionAbsId? (a.absIds.zip a.fd.regions) r |>.getD 0) = a.fd.remSlotTysFor r)
    (hreq_main : ∀ r ∈ a.fd.regions,
      fracsReq' (lookupRegionAbsId? (a.absIds.zip a.fd.regions) r |>.getD 0) =
        shrFoldNested ((a.shrs.filter (fun e => e.ρ == r)).map fun e => (e.ρ, e.ℓ_out, e.q, e.u_pl)))
    (hout_main : ∀ r ∈ a.fd.regions,
      fracsOut' (lookupRegionAbsId? (a.absIds.zip a.fd.regions) r |>.getD 0) =
        shrFoldNested (a.inShrs.filter (fun x => x.1 == r)))
    (harg_pm_out : ∀ r ∈ a.fd.regions, ∀ hvs, hvs.length = (a.projMutOutDirOf r ++ a.projMutOutNestSymOf r).length →
      concreteProjMut (GF := GF) γt r (a.projMutOutDirOf r ++ a.projMutOutNestSymOf r) hvs ⊢
        absProjMutOutputs (GF := GF) γt a.S_sym (a.A_in r).2
          (flattenDataValsToTys
            ((a.projMutOutDirOf r ++ a.projMutOutNestSymOf r).map fun q => giveBackDataTy [r] q.1)
            (((a.A_in r).2.filterMap AbsProj.projBorrowsSlotData?).map Prod.snd) hvs))
    (harg_ps_out : ∀ r, rawShrTokBag (GF := GF) γt (shrTokAt r a.symShrs) ∗
      concreteProjShr γt r (a.projShrOutDirOf r ++ a.projShrOutNestOf r) ⊢
      absProjShrOutputs γt a.S_sym (a.A_in r).2)
    (hret_pm_in : ∀ r, (a.projMutInDirOf r = [] ∨ a.projMutInNestOf r = []) →
      ∀ hvs, hvs.length = (a.projMutInDirOf r ++ a.projMutInNestOf r).length →
      absProjMutInputs (GF := GF) γt a.S_sym' (a.A_out r).2 hvs ⊢
        concreteProjMut γt r (a.projMutInDirOf r ++ a.projMutInNestOf r) hvs)
    (hret_ps_in : ∀ r, absProjShrInputs (GF := GF) γt a.S_sym' (a.A_out r).2 ⊢
      rawShrTokBag (GF := GF) γt (shrTokAt r (a.symBs.flatMap RetSymBLeafN.shrRets)) ∗
        concreteProjShr γt r (a.projShrInDirOf r ++ a.projShrInNestOf r))
    (ha_loansIn : ∀ r, a.loansInOf r = llbcLoansAt r a.fd.retTy a.v_ret_llbc)
    (ha_projMutIn : ∀ r, a.projMutInDirOf r ++ a.projMutInNestOf r =
      llbcMutProjSlotsAt r a.fd.retTy a.v_ret_llbc ++ llbcNestedRetMutProjSlotsAt r a.fd.retTy a.v_ret_llbc)
    {newEdges : List (HandoffEdge GF)}
    (hnewEdges : newEdges =
      (a.fd.regions.filter (fun ρ' => !a.nestedInner.contains ρ')).flatMap fun ρ' =>
        (a.nestedInner.filter (fun ρ_in => (a.outerOf ρ_in).contains ρ')).map fun ρ_in =>
          ⟨(lookupRegionAbsId? (a.absIds.zip a.fd.regions) ρ').getD 0,
           (lookupRegionAbsId? (a.pipeIds.zip a.nestedInner) ρ_in).getD 0,
           outerChildEdge ρ' ρ_in, iprop(emp)⟩) :
    ∀ r ∈ a.fd.regions, a.nestedInner.contains r = Bool.false → ∀ bm,
      (r, Bool.false, [bm]) ∈ pairRegionsWithNestedBacks a.fd.regions a.nestedInner backHVs →
      let aid_m := (lookupRegionAbsId? (a.absIds.zip a.fd.regions) r).getD 0
      let outEdges := (a.nestedInner.filter (fun r_in => (a.outerOf r_in).contains r)).filterMap fun r_in =>
        (lookupRegionAbsId? (a.pipeIds.zip a.nestedInner) r_in).map fun id_p => (id_p, outerEdgeTys r r_in)
      let A_m : RegionAbs := ⟨aid_m, [r], (a.A_in r).1 ++ (a.A_out r).1, (a.A_in r).2 ++ (a.A_out r).2, [], outEdges, noPureShr⟩
      nestedMainOutEntry γt E resBor resLoan outerChildEdge outerChildEdgeShr a r bm ⊢
        OwnAbsEntryNested γt E a.L' a.S' a.S_sym' ρ_abs ctx'
          (fracsReq' aid_m) (fracsOut' aid_m) A_m
          (edgesExtraOuts newEdges aid_m) (edgesExtraIns newEdges aid_m)
          (edgesExtraShrOuts newEdges aid_m) (edgesExtraShrIns newEdges aid_m) := by
  have hpe := mkNested_pure_edges_aux (GF := GF) (ctx' := ctx') (outerChildEdge := outerChildEdge) (a := a)
      (newEdges := newEdges) hnewEdges
      hne hoe hndR hndNI hlenA hlenP hnd_ids hws2 hret_child hret_regs
      hA_in_vals_mk hL_in_mk hL_inShrs hno_triples_in_mk hbor_fa_mk
      hb hperm_all hctx_cons_pipe hctx_cons_outer hctx_edge_outer hctx_edge_pipe
  exact mkNested_mainOut_br_aux (GF := GF) (γt := γt) (E := E) (ctx' := ctx')
      (fracsReq' := fracsReq') (fracsOut' := fracsOut') (backHVs := backHVs)
      (ρ_abs := ρ_abs) (resBor := resBor) (resLoan := resLoan)
      (outerChildEdge := outerChildEdge) (outerChildEdgeShr := outerChildEdgeShr)
      (outerEdgeTys := outerEdgeTys) (noPureShr := noPureShr) (a := a)
      ha_projMutOutDir hA_in_vals_mk hno_pl_in_mk hin_loans_nil_mk
      hfm_sym_mk hout_prep_mk hin_bsr_mk
      hb hmut_L hshr_L hS_shrs hS_in hS_sym_old hnoStaticReg hpure hback
      hpe.2.2.1 hpe.2.2.2.1 hpe.2.2.2.2.1 hpe.2.2.2.2.2.1 hpe.2.2.2.2.2.2.1
      hpe.2.2.2.2.2.2.2.1 hpe.2.2.2.2.2.2.2.2.1 hpe.2.2.2.2.2.2.2.2.2.2.2.1
      hctx_resBor_dir hctx_resLoan hctx_rem_main hctx_remShr_outer hctx_cons_outer
      hpe.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hpe.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      hreq_main hout_main harg_pm_out harg_ps_out hret_pm_in hret_ps_in
      (newEdges := newEdges) hpe.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1
      hpe.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ha_loansIn ha_projMutIn

omit [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem mkNested_rs_arg_prep
    {L L' : Loan → LLBC.Loan} {S' : ShrCtx} {S_sym_in S_sym' : SymCtx} {Ω_n : State}
    {fd : FunDecl} {argVals : List Val} {arg_llbcs : List LLBC.Val}
    {absIds pipeIds : List AbsId}
    {A_in A_out : RegionVar → List Val × List AbsProj}
    {A_in_dir A_in_nest : RegionVar → List Val}
    {P_in P_out : RegionVar → List AbsProj}
    {v_out : Val} {v_ret_llbc : LLBC.Val} {hv_ret : DataVal}
    {muts : List RetMutLeafN} {shrs : List RetShrLeafN} {syms : List RetSymLeafN} {symBs : List RetSymBLeafN}
    {inShrs : List (RegionVar × Loan × PosFrac × LLBC.Val)}
    {symShrs allShrs shrRets : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val)}
    {backHVs : List (BackClosure Eff)}
    (hndR : fd.regions.Nodup)
    (hsub_ni : ∀ r ∈ nestedInnerRegionsOf fd.regions (fd.params.map Prod.snd) fd.retTy, r ∈ fd.regions)
    (hndNI : (nestedInnerRegionsOf fd.regions (fd.params.map Prod.snd) fd.retTy).Nodup)
    (hws2 : wellShapedNested2Sig fd.regions (fd.params.map Prod.snd) fd.retTy = Bool.true)
    (hret_child : retNestedChildMatchesErase fd.regions (fd.params.map Prod.snd) fd.retTy = Bool.true)
    (hback_len : backHVs.length = fd.regions.length +
      (nestedInnerRegionsOf fd.regions (fd.params.map Prod.snd) fd.retTy).length)
    (hpin_nested : ∀ r ∈ fd.regions,
      ProjInputsNested Ω_n r argVals (fd.params.map Prod.snd)
        (A_in_dir r) (A_in_nest r) (A_in r).2 (P_in r))
    (hA_in_vals : ∀ r ∈ fd.regions, (A_in r).1 = A_in_dir r ++ A_in_nest r)
    (hL_in_dir : ∀ r ∈ fd.regions, ∀ p ∈ (A_in_dir r).flatMap activeBorrowMutTys, L' p.1 = L p.1)
    (hL_in_nest : ∀ r ∈ fd.regions, ∀ p ∈ (A_in_nest r).flatMap activeBorrowMutTys, L' p.1 = L p.1)
    (hin_shr_reg : ∀ x ∈ inShrs, x.1 ∈ fd.regions)
    (h_in_bsr : ∀ r ∈ fd.regions, ∀ ps_dir ps_nest projs_in pipe_in,
      ProjInputsNested Ω_n r argVals (fd.params.map Prod.snd)
        ps_dir ps_nest projs_in pipe_in →
      ∀ ℓ, (ps_dir ++ ps_nest).any (Val.containsBorrowShrRes ℓ) = Bool.true ↔
        ∃ x ∈ inShrs, x.1 = r ∧ x.2.1 = ℓ)
    (h_arg_slots : ∀ r ∈ fd.regions, ∀ ps_dir ps_nest projs_in pipe_in,
      ProjInputsNested Ω_n r argVals (fd.params.map Prod.snd)
        ps_dir ps_nest projs_in pipe_in →
      List.Forall₂ (fun kp sl => kp.1 = L sl.1 ∧ kp.2 = sl.2)
        (llbcBorrowsOutListAtNested r fd.params arg_llbcs)
        (ps_dir.flatMap activeBorrowMutTys) ∧
      ((fd.params.zip arg_llbcs).flatMap fun q => llbcNestedPendingLoansAt r q.1.2 q.2) =
        pipe_in.filterMap (fun p => match p with | .pendingProjLoans ℓ τ_in _ => some (L ℓ, τ_in) | _ => none) ∧
      (∀ p ∈ pipe_in, ∃ ℓ τ_in, p = .pendingProjLoans ℓ τ_in [r]) ∧
      ((fd.params.zip arg_llbcs).flatMap fun q => llbcNestedParamMutSlotsAt r q.1.2 q.2) =
        ((fd.params.zip (argVals.zip arg_llbcs)).flatMap fun q => llbcNestedParamMutSlotsConcrete r q.1.2 q.2.1 q.2.2) ++
        ((fd.params.zip (argVals.zip arg_llbcs)).flatMap fun q => llbcNestedParamMutSlotsSym r q.1.2 q.2.1 q.2.2) ∧
      TyFlattenTargetMatchList r
        (((fd.params.zip (argVals.zip arg_llbcs)).flatMap fun q =>
          llbcNestedParamMutSlotsConcrete r q.1.2 q.2.1 q.2.2).map Prod.fst)
        ((ps_nest.flatMap activeBorrowMutTys).map fun p => eraseTyData p.2) ∧
      (∀ p ∈ ps_nest.flatMap activeBorrowMutTys, isNestedMutSlot p.2 = Bool.false) ∧
      TyFlattenTargetMatchList r
        ((((fd.params.zip arg_llbcs).flatMap fun q => llbcMutProjSlotsAt r q.1.2 q.2) ++
          ((fd.params.zip (argVals.zip arg_llbcs)).flatMap fun q =>
            llbcNestedParamMutSlotsSym r q.1.2 q.2.1 q.2.2)).map Prod.fst)
        ((projs_in.filterMap AbsProj.projBorrowsSlotData?).map Prod.snd))
    {a : NestedCallRsArgs}
    (ha : a = mkNested_rsArgs L L' S' S_sym_in S_sym' fd argVals arg_llbcs absIds pipeIds
      A_in A_out A_in_dir A_in_nest P_in P_out v_out v_ret_llbc hv_ret
      muts shrs syms symBs inShrs symShrs allShrs shrRets) :
    (∀ r ∈ a.fd.regions, (a.A_in r).1 = a.A_in_dir r ++ a.A_in_nest r) ∧
    (∀ r ∈ a.fd.regions, ∀ p ∈ (a.A_in_dir r).flatMap activeBorrowMutTys, a.L' p.1 = a.L p.1) ∧
    (∀ r ∈ a.fd.regions, ∀ p ∈ (a.A_in_nest r).flatMap activeBorrowMutTys, a.L' p.1 = a.L p.1) ∧
    (∀ r ∈ a.fd.regions, ∀ p ∈ (a.A_in r).2, p.isProjLoans = Bool.false ∧ p.isPending = Bool.false) ∧
    (∀ r ∈ a.fd.regions, ∀ w ∈ a.A_in_dir r ++ a.A_in_nest r, activeLoanMutTys w = []) ∧
    (∀ r ∈ a.fd.regions, ∀ w ∈ a.A_in_dir r ++ a.A_in_nest r, ∀ ℓs p ℓ, ¬ valShrTriples w ℓs p ℓ) ∧
    (∀ r ∈ a.fd.regions,
      List.Forall₂ (fun kp sl => kp.1 = a.L sl.1 ∧ kp.2 = sl.2)
        (a.borrowsOutOf r) ((a.A_in_dir r).flatMap activeBorrowMutTys) ∧
      ((a.fd.params.zip a.arg_llbcs).flatMap fun q => llbcNestedPendingLoansAt r q.1.2 q.2) =
        (a.P_in r).filterMap (fun p => match p with | .pendingProjLoans ℓ τ_in _ => some (a.L ℓ, τ_in) | _ => none) ∧
      (∀ p ∈ a.P_in r, ∃ ℓ τ_in, p = .pendingProjLoans ℓ τ_in [r]) ∧
      a.projMutOutNestOf r = a.projMutOutNestConcOf r ++ a.projMutOutNestSymOf r ∧
      TyFlattenTargetMatchList r ((a.projMutOutNestConcOf r).map Prod.fst)
        (((a.A_in_nest r).flatMap activeBorrowMutTys).map fun p => eraseTyData p.2) ∧
      (∀ p ∈ (a.A_in_nest r).flatMap activeBorrowMutTys, isNestedMutSlot p.2 = Bool.false) ∧
      TyFlattenTargetMatchList r ((a.projMutOutDirOf r ++ a.projMutOutNestSymOf r).map Prod.fst)
        (((a.A_in r).2.filterMap AbsProj.projBorrowsSlotData?).map Prod.snd)) ∧
    (∀ r ∈ a.nestedInner,
      (∀ p ∈ a.loansInOf r, isNestedMutSlot p.2 = Bool.false) ∧
      (∀ kp ∈ a.borrowsOutOf r, isNestedMutSlot kp.2 = Bool.false) ∧
      (a.projMutOutDirOf r = [] ∨ a.projMutOutNestConcOf r ++ a.projMutOutNestSymOf r = []) ∧
      (a.projMutInDirOf r = [] ∨ a.projMutInNestOf r = [])) ∧
    (∀ r ∈ a.fd.regions, a.nestedInner.contains r = Bool.false →
      (a.A_in_nest r).flatMap activeBorrowMutTys = [] ∧
      a.projMutOutNestSymOf r = [] ∧
      a.projMutInNestOf r = [] ∧
      a.projShrInNestOf r = [] ∧
      a.projShrOutNestOf r = []) ∧
    (∀ r ℓ, ((a.A_in_dir r ++ a.A_in_nest r).any (Val.containsTopBorrowShrRes ℓ)) = Bool.true ↔
      ∃ x ∈ a.inShrs, x.1 = r ∧ x.2.1 = ℓ) ∧
    backHVs.length = a.fd.regions.length + (a.fd.regions.filter (fun r => a.nestedInner.contains r)).length := by
  subst ha
  let a := mkNested_rsArgs L L' S' S_sym_in S_sym' fd argVals arg_llbcs absIds pipeIds
    A_in A_out A_in_dir A_in_nest P_in P_out v_out v_ret_llbc hv_ret
    muts shrs syms symBs inShrs symShrs allShrs shrRets
  have harg_slots_in : ∀ r ∈ fd.regions,
      List.Forall₂ (fun kp sl => kp.1 = L sl.1 ∧ kp.2 = sl.2)
        (llbcBorrowsOutListAtNested r fd.params arg_llbcs)
        ((A_in_dir r).flatMap activeBorrowMutTys) := fun r hr =>
    (h_arg_slots r hr _ _ _ _ (hpin_nested r hr)).1
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro r hr; dsimp only [a, mkNested_rsArgs] at hr ⊢
    rw [ite_true_mk _ _ hr, ite_true_mk _ _ hr, ite_true_mk _ _ hr]; exact hA_in_vals r hr
  · intro r hr p hp; dsimp only [a, mkNested_rsArgs] at hr hp ⊢
    rw [ite_true_mk _ _ hr] at hp; exact hL_in_dir r hr p hp
  · intro r hr p hp; dsimp only [a, mkNested_rsArgs] at hr hp ⊢
    rw [ite_true_mk _ _ hr] at hp; exact hL_in_nest r hr p hp
  · intro r hr p hp; dsimp only [a, mkNested_rsArgs] at hr hp ⊢; rw [ite_true_mk _ _ hr] at hp
    exact (projInputsNested_vals_projs_wf (hpin_nested r hr)).2 p hp
  · intro r hr w hw; dsimp only [a, mkNested_rsArgs] at hr hw ⊢; rw [ite_true_mk _ _ hr, ite_true_mk _ _ hr] at hw
    exact (projInputsNested_vals_projs_wf (hpin_nested r hr)).1 w hw |>.1
  · intro r hr w hw; dsimp only [a, mkNested_rsArgs] at hr hw ⊢; rw [ite_true_mk _ _ hr, ite_true_mk _ _ hr] at hw
    exact (projInputsNested_vals_projs_wf (hpin_nested r hr)).1 w hw |>.2
  · intro r hr; dsimp only [a, mkNested_rsArgs] at hr ⊢
    rw [ite_true_mk _ _ hr, ite_true_mk _ _ hr, ite_true_mk _ _ hr]
    exact ⟨harg_slots_in r hr, (h_arg_slots r hr _ _ _ _ (hpin_nested r hr)).2⟩
  · exact mkNested_nest_prep hsub_ni hws2 hret_child hpin_nested
      fun r hr ps_dir ps_nest projs_in pipe_in hpi => (h_arg_slots r hr ps_dir ps_nest projs_in pipe_in hpi).2.2.2.1
  · intro r hr hnf; dsimp only [a, mkNested_rsArgs] at hr hnf ⊢; rw [ite_true_mk _ _ hr]
    exact mkNested_out_prep hpin_nested
      (fun r hr ps_dir ps_nest projs_in pipe_in hpi => (h_arg_slots r hr ps_dir ps_nest projs_in pipe_in hpi).2.2.2.1)
      r hr hnf
  · exact mkNested_in_bsr hpin_nested hin_shr_reg h_in_bsr
  · dsimp only [a, mkNested_rsArgs]
    exact hback_len.trans (by rw [list_filter_contains_length_eq_mk hndR hsub_ni hndNI])

private theorem mkNested_rs_to_ownAbsList_finish
    {γt : LLBC.ThreadId} {E : CoPset}
    {L L' : Loan → LLBC.Loan} {S' : ShrCtx} {S_sym_in S_sym' : SymCtx}
    {ctx' : NestedResCtx GF}
    {fracsReq' fracsOut' : AbsId → FracMap}
    {fd : FunDecl} {argVals : List Val} {arg_llbcs : List LLBC.Val}
    {absIds pipeIds : List AbsId}
    {A_in A_out : RegionVar → List Val × List AbsProj}
    {A_in_dir A_in_nest : RegionVar → List Val}
    {P_in P_out : RegionVar → List AbsProj}
    {As : List RegionAbs} {v_out : Val} {v_ret_llbc : LLBC.Val} {hv_ret : DataVal}
    {muts : List RetMutLeafN} {shrs : List RetShrLeafN} {syms : List RetSymLeafN} {symBs : List RetSymBLeafN}
    {inShrs : List (RegionVar × Loan × PosFrac × LLBC.Val)}
    {symShrs allShrs shrRets : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val)}
    {backHVs : List (BackClosure Eff)} {ρ_abs : SemEnv Eff}
    {resBor : LLBC.Loan → LLBC.Val → ShrList → IProp GF}
    {resLoan : LLBC.Loan → LLBC.Val → ShrList → DataVal → IProp GF}
    {remAbs : RegionVar → List DataVal → IProp GF}
    {outerChildEdge : RegionVar → RegionVar → List DataVal → IProp GF}
    {remAbsShr : RegionVar → IProp GF}
    {outerChildEdgeShr : RegionVar → RegionVar → IProp GF}
    {pipeChildTys : RegionVar → List DataTy}
    {outerEdgeTys : RegionVar → RegionVar → List DataTy}
    {noPureShr : Bool}
    {a : NestedCallRsArgs}
    {newEdges : List (HandoffEdge GF)}
    (ha : a = mkNested_rsArgs L L' S' S_sym_in S_sym' fd argVals arg_llbcs absIds pipeIds
      A_in A_out A_in_dir A_in_nest P_in P_out v_out v_ret_llbc hv_ret
      muts shrs syms symBs inShrs symShrs allShrs shrRets)
    (hconc : nestedCallRegionsPred γt E resBor resLoan remAbs outerChildEdge remAbsShr outerChildEdgeShr
        fd arg_llbcs v_ret_llbc shrRets allShrs backHVs ⊢
      [∗list] entry ∈ pairRegionsWithNestedBacks a.fd.regions a.nestedInner backHVs,
        let r := entry.1
        if entry.2.1 then
          match entry.2.2 with
          | [b_pipe, b_main] =>
              iprop(nestedPipeEntry γt E resBor resLoan remAbs outerChildEdge remAbsShr outerChildEdgeShr a r b_pipe ∗
                nestedMainNestEntry γt E remAbs remAbsShr a r b_main)
          | _ => iprop(False)
        else
          match entry.2.2 with
          | [b_main] => nestedMainOutEntry γt E resBor resLoan outerChildEdge outerChildEdgeShr a r b_main
          | _ => iprop(False))
    (hAs_congr : As = buildNestedAbsList a.fd.regions a.nestedInner a.absIds a.pipeIds a.outerOf
      (fun _ => []) (fun r => a.P_in r ++ a.P_out r)
      (fun r => (a.A_in r).1 ++ (a.A_out r).1) (fun r => (a.A_in r).2 ++ (a.A_out r).2)
      pipeChildTys outerEdgeTys noPureShr)
    (hlen_back_mk : backHVs.length = a.fd.regions.length +
      (a.fd.regions.filter (fun r => a.nestedInner.contains r)).length)
    (hpipe_br : ∀ r ∈ a.fd.regions, a.nestedInner.contains r = Bool.true → ∀ bp bm,
      (r, Bool.true, [bp, bm]) ∈ pairRegionsWithNestedBacks a.fd.regions a.nestedInner backHVs →
      let aid_p := (lookupRegionAbsId? (a.pipeIds.zip a.nestedInner) r).getD 0
      let aid_m := (lookupRegionAbsId? (a.absIds.zip a.fd.regions) r).getD 0
      let waits := (a.outerOf r).filterMap (lookupRegionAbsId? (a.absIds.zip a.fd.regions))
      let A_p : RegionAbs := ⟨aid_p, [r], [], a.P_in r ++ a.P_out r, waits, [(aid_m, pipeChildTys r)], noPureShr⟩
      nestedPipeEntry γt E resBor resLoan remAbs outerChildEdge remAbsShr outerChildEdgeShr a r bp ⊢
        OwnAbsEntryNested γt E a.L' a.S' a.S_sym' ρ_abs ctx'
          (fracsReq' aid_p) (fracsOut' aid_p) A_p
          (edgesExtraOuts newEdges aid_p) (edgesExtraIns newEdges aid_p)
          (edgesExtraShrOuts newEdges aid_p) (edgesExtraShrIns newEdges aid_p))
    (hmainNest_br : ∀ r ∈ a.fd.regions, a.nestedInner.contains r = Bool.true → ∀ bp bm,
      (r, Bool.true, [bp, bm]) ∈ pairRegionsWithNestedBacks a.fd.regions a.nestedInner backHVs →
      let aid_p := (lookupRegionAbsId? (a.pipeIds.zip a.nestedInner) r).getD 0
      let aid_m := (lookupRegionAbsId? (a.absIds.zip a.fd.regions) r).getD 0
      let A_m : RegionAbs := ⟨aid_m, [r], (a.A_in r).1 ++ (a.A_out r).1, (a.A_in r).2 ++ (a.A_out r).2, [aid_p], [], noPureShr⟩
      nestedMainNestEntry γt E remAbs remAbsShr a r bm ⊢
        OwnAbsEntryNested γt E a.L' a.S' a.S_sym' ρ_abs ctx'
          (fracsReq' aid_m) (fracsOut' aid_m) A_m
          (edgesExtraOuts newEdges aid_m) (edgesExtraIns newEdges aid_m)
          (edgesExtraShrOuts newEdges aid_m) (edgesExtraShrIns newEdges aid_m))
    (hmainOut_br : ∀ r ∈ a.fd.regions, a.nestedInner.contains r = Bool.false → ∀ bm,
      (r, Bool.false, [bm]) ∈ pairRegionsWithNestedBacks a.fd.regions a.nestedInner backHVs →
      let aid_m := (lookupRegionAbsId? (a.absIds.zip a.fd.regions) r).getD 0
      let outEdges := (a.nestedInner.filter (fun r_in => (a.outerOf r_in).contains r)).filterMap fun r_in =>
        (lookupRegionAbsId? (a.pipeIds.zip a.nestedInner) r_in).map fun id_p => (id_p, outerEdgeTys r r_in)
      let A_m : RegionAbs := ⟨aid_m, [r], (a.A_in r).1 ++ (a.A_out r).1, (a.A_in r).2 ++ (a.A_out r).2, [], outEdges, noPureShr⟩
      nestedMainOutEntry γt E resBor resLoan outerChildEdge outerChildEdgeShr a r bm ⊢
        OwnAbsEntryNested γt E a.L' a.S' a.S_sym' ρ_abs ctx'
          (fracsReq' aid_m) (fracsOut' aid_m) A_m
          (edgesExtraOuts newEdges aid_m) (edgesExtraIns newEdges aid_m)
          (edgesExtraShrOuts newEdges aid_m) (edgesExtraShrIns newEdges aid_m)) :
    nestedCallRegionsPred γt E resBor resLoan remAbs outerChildEdge remAbsShr outerChildEdgeShr
      fd arg_llbcs v_ret_llbc shrRets allShrs backHVs ⊢
      OwnAbsListNested γt E L' S' S_sym' ρ_abs ctx' fracsReq' fracsOut' As
        (edgesExtraOuts newEdges) (edgesExtraIns newEdges)
        (edgesExtraShrOuts newEdges) (edgesExtraShrIns newEdges) := by
  refine (hconc.trans (BI.BigSepL.bigSepL_mono fun {_ entry} _ => ?_)).trans
    (mkNested_rs_body_prefix (GF := GF) (γt := γt) (E := E) (ctx' := ctx')
      (fracsReq' := fracsReq') (fracsOut' := fracsOut') (As := As) (backHVs := backHVs)
      (resBor := resBor) (resLoan := resLoan) (remAbs := remAbs)
      (outerChildEdge := outerChildEdge) (remAbsShr := remAbsShr) (outerChildEdgeShr := outerChildEdgeShr)
      (pipeChildTys := pipeChildTys) (outerEdgeTys := outerEdgeTys) (noPureShr := noPureShr) (a := a)
      (newEdges := newEdges) (ρ_abs := ρ_abs)
      hAs_congr hlen_back_mk hpipe_br hmainNest_br hmainOut_br |>.trans ?_)
  · cases entry.2.1 <;> simp only [↓reduceIte, Bool.false_eq_true]
    · cases entry.2.2 with
      | nil => exact .rfl
      | cons _ r1 => cases r1 <;> (dsimp only [nestedMainOutEntry]; exact .rfl)
    · cases entry.2.2 with
      | nil => exact .rfl
      | cons _ r1 =>
        cases r1 with
        | nil => exact .rfl
        | cons _ r2 => cases r2 <;> (dsimp only [nestedPipeEntry, nestedMainNestEntry]; exact .rfl)
  · subst ha; exact .rfl

private theorem pairRegionsWithNestedBacks_mem_fst :
    ∀ {rs ni : List RegionVar} {bs : List (BackClosure Eff)} {e},
      e ∈ pairRegionsWithNestedBacks rs ni bs → e.1 ∈ rs
  | [], _, _, _, h => by simp [pairRegionsWithNestedBacks] at h
  | _ :: _, ni, bs, e, h => by
    dsimp only [pairRegionsWithNestedBacks] at h
    split at h
    · cases bs with
      | nil => cases h
      | cons _ bs' =>
        cases bs' with
        | nil => cases h
        | cons _ _ =>
          rcases List.mem_cons.mp h with rfl | ht
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (pairRegionsWithNestedBacks_mem_fst ht)
    · cases bs with
      | nil => cases h
      | cons _ _ =>
        rcases List.mem_cons.mp h with rfl | ht
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (pairRegionsWithNestedBacks_mem_fst ht)

private theorem projInput_no_symWithTy {Ω : State} {r : RegionVar} :
    ∀ {v : Val} {τ : Ty} {vals : List Val} {projs : List AbsProj},
      ProjInput Ω r v τ vals projs →
      ∀ w ∈ vals, ∀ σ τ', valContainsSymWithTy w σ τ' = Bool.false
  | _, _, _, _, .ignore _, _, hw, _, _ => by cases hw
  | _, _, _, _, .pair h₀ h₁, _, hw, σ, τ' => by
    rcases List.mem_append.mp hw with hw₀ | hw₁
    · exact projInput_no_symWithTy h₀ _ hw₀ σ τ'
    · exact projInput_no_symWithTy h₁ _ hw₁ σ τ'
  | _, _, _, _, .sumLeft h _ _, _, hw, σ, τ' => projInput_no_symWithTy h _ hw σ τ'
  | _, _, _, _, .sumRight h _ _, _, hw, σ, τ' => projInput_no_symWithTy h _ hw σ τ'
  | _, _, _, _, .shared _, w, hw, σ, τ' => by
    simp only [List.mem_singleton] at hw; subst hw; rfl
  | _, _, _, _, .sharedOpaque _ _ _ _ _, w, hw, σ, τ' => by
    split at hw
    · simp only [List.mem_singleton] at hw; subst hw; rfl
    · cases hw
  | _, _, _, _, .sharedNested _ _ _ _ hinner, w, hw, σ, τ' => by
    rcases List.mem_append.mp hw with hw_l | hw_in
    · split at hw_l
      · simp only [List.mem_singleton] at hw_l; subst hw_l; rfl
      · cases hw_l
    · exact projInput_no_symWithTy hinner _ hw_in σ τ'
  | _, _, _, _, .mut _, w, hw, σ, τ' => by
    simp only [List.mem_singleton] at hw; subst hw; rfl
  | _, _, _, _, .symProj _ _ _ _ _, _, hw, _, _ => by cases hw

private theorem nested_projInput_no_symWithTy {Ω : State} {r : RegionVar} :
    ∀ {allowAny : Bool} {v : Val} {τ : Ty} {dir nest : List Val} {projs pipe : List AbsProj},
      ProjInputNested Ω r allowAny v τ dir nest projs pipe →
      ∀ w ∈ dir ++ nest, ∀ σ τ', valContainsSymWithTy w σ τ' = Bool.false
  | _, _, _, _, _, _, _, .base h, w, hw, σ, τ' => by
    rw [List.append_nil] at hw
    exact projInput_no_symWithTy h w hw σ τ'
  | _, _, _, _, _, _, _, .pair h₀ h₁, w, hw, σ, τ' => by
    simp only [List.mem_append] at hw
    rcases hw with (h | h) | (h | h)
    · exact nested_projInput_no_symWithTy h₀ w (List.mem_append_left _ h) σ τ'
    · exact nested_projInput_no_symWithTy h₁ w (List.mem_append_left _ h) σ τ'
    · exact nested_projInput_no_symWithTy h₀ w (List.mem_append_right _ h) σ τ'
    · exact nested_projInput_no_symWithTy h₁ w (List.mem_append_right _ h) σ τ'
  | _, _, _, _, _, _, _, .sumLeft h _ _, w, hw, σ, τ' => nested_projInput_no_symWithTy h w hw σ τ'
  | _, _, _, _, _, _, _, .sumRight h _ _, w, hw, σ, τ' => nested_projInput_no_symWithTy h w hw σ τ'
  | _, _, _, _, _, _, _, .mutNested (ρ' := ρ') _ _ _ hinner, w, hw, σ, τ' => by
    by_cases hrr : r == ρ'
    · simp only [hrr, ↓reduceIte, List.append_nil, List.mem_singleton] at hw
      subst hw; rfl
    · simp only [hrr, Bool.false_eq_true, ↓reduceIte, List.nil_append] at hw
      exact nested_projInput_no_symWithTy hinner w hw σ τ'
  | _, _, _, _, _, _, _, .symProjInner _ _ _ _, _, hw, _, _ => by cases hw

private theorem nested_projInputs_no_symWithTy {Ω : State} {r : RegionVar} :
    ∀ {vs : List Val} {τs : List Ty} {dir nest : List Val} {projs pipe : List AbsProj},
      ProjInputsNested Ω r vs τs dir nest projs pipe →
      ∀ w ∈ dir ++ nest, ∀ σ τ', valContainsSymWithTy w σ τ' = Bool.false
  | _, _, _, _, _, _, .nil, _, hw, _, _ => by cases hw
  | _, _, _, _, _, _, .cons hh ht, w, hw, σ, τ' => by
    simp only [List.mem_append] at hw
    rcases hw with (h | h) | (h | h)
    · exact nested_projInput_no_symWithTy hh w (List.mem_append_left _ h) σ τ'
    · exact nested_projInputs_no_symWithTy ht w (List.mem_append_left _ h) σ τ'
    · exact nested_projInput_no_symWithTy hh w (List.mem_append_right _ h) σ τ'
    · exact nested_projInputs_no_symWithTy ht w (List.mem_append_right _ h) σ τ'

private theorem projOutput_containsSym_fresh_nl {Ω : State} {τ : Ty} {v_out : Val}
    {A_out : RegionVar → List Val × List AbsProj}
    (h : ProjOutput Ω τ v_out A_out) :
    (∀ σ, v_out.containsSym σ = Bool.true → Ω.FreshSym σ) ∧
    (∀ r w σ, w ∈ (A_out r).1 → w.containsSym σ = Bool.true → Ω.FreshSym σ) := by
  induction h with
  | @symbolic _ σ _ hf =>
    refine ⟨fun σ' hc => ?_, fun _ _ _ hw => by cases hw⟩
    simp only [Val.containsSym, beq_iff_eq] at hc; subst hc; exact hf
  | pair _ _ _ ih₀ ih₁ =>
    refine ⟨fun σ hc => ?_, fun r w σ hw hcw => ?_⟩
    · simp only [Val.containsSym, Bool.or_eq_true] at hc
      rcases hc with h0 | h1
      · exact ih₀.1 σ h0
      · exact ih₁.1 σ h1
    · rcases List.mem_append.mp hw with hw0 | hw1
      · exact ih₀.2 r w σ hw0 hcw
      · exact ih₁.2 r w σ hw1 hcw
  | @shared ρ τ_s σ _ _ hf _ _ _ =>
    refine ⟨fun _ hc => by simp [Val.containsSym] at hc, fun r w σ' hw hcw => ?_⟩
    by_cases hcond : (r == ρ) = Bool.true
    · simp only [hcond, ↓reduceIte, List.mem_singleton] at hw; subst hw
      cases hbor : τ_s.hasBorrows
      · simp only [hbor, Val.mkSym, ↓reduceIte, Bool.false_eq_true, Val.containsSym, beq_iff_eq] at hcw
        subst hcw; exact hf
      · simp only [hbor, Val.mkSym, ↓reduceIte, Val.containsSym, beq_iff_eq] at hcw
        subst hcw; exact hf
    · simp only [hcond, Bool.false_eq_true, ↓reduceIte] at hw; cases hw
  | @sharedUnfold ρ _ _ v_in A_in _ _ _ _ _ ih =>
    refine ⟨fun _ hc => by simp [Val.containsSym] at hc, fun r w σ' hw hcw => ?_⟩
    rcases List.mem_append.mp hw with hw_l | hw_in
    · split at hw_l
      · simp only [List.mem_singleton] at hw_l; subst hw_l
        exact ih.1 σ' hcw
      · cases hw_l
    · exact ih.2 r w σ' hw_in hcw
  | @«mut» ρ _ σ _ _ hf _ =>
    refine ⟨fun σ' hc => ?_, fun r w _ hw hcw => ?_⟩
    · simp only [Val.containsSym, beq_iff_eq] at hc; subst hc; exact hf
    · by_cases hcond : (r == ρ) = Bool.true
      · simp only [hcond, ↓reduceIte, List.mem_singleton] at hw; subst hw
        simp [Val.containsSym] at hcw
      · simp only [hcond, Bool.false_eq_true, ↓reduceIte] at hw; cases hw
  | @symProj τ_sp σ _ _ hf =>
    refine ⟨fun σ' hc => ?_, fun r _ _ hw => ?_⟩
    · simp only [Val.containsSym, beq_iff_eq] at hc; subst hc; exact hf
    · by_cases hcond : Ty.containsRegion r τ_sp = Bool.true <;> simp [hcond] at hw

private theorem projOutputNested_containsSym_fresh_nl {Ω : State} {τ : Ty} {v_out : Val}
    {A_out : RegionVar → List Val × List AbsProj} {P_out : RegionVar → List AbsProj}
    (h : ProjOutputNested Ω τ v_out A_out P_out) :
    (∀ σ, v_out.containsSym σ = Bool.true → Ω.FreshSym σ) ∧
    (∀ r w σ, w ∈ (A_out r).1 → w.containsSym σ = Bool.true → Ω.FreshSym σ) := by
  induction h with
  | base hb => exact projOutput_containsSym_fresh_nl hb
  | pair _ _ _ ih₀ ih₁ =>
    refine ⟨fun σ hc => ?_, fun r w σ hw hcw => ?_⟩
    · simp only [Val.containsSym, Bool.or_eq_true] at hc
      rcases hc with h0 | h1
      · exact ih₀.1 σ h0
      · exact ih₁.1 σ h1
    · rcases List.mem_append.mp hw with hw0 | hw1
      · exact ih₀.2 r w σ hw0 hcw
      · exact ih₁.2 r w σ hw1 hcw
  | @refMutNested ρ' _ _ σ _ _ _ _ hf =>
    refine ⟨fun σ' hc => ?_, fun r w _ hw hcw => ?_⟩
    · simp only [Val.containsSym, beq_iff_eq] at hc; subst hc; exact hf
    · by_cases hcond : (r == ρ') = Bool.true
      · simp only [hcond, ↓reduceIte, List.mem_singleton] at hw
        rw [hw] at hcw; simp [Val.containsSym] at hcw
      · simp only [hcond, Bool.false_eq_true, ↓reduceIte] at hw; cases hw

private theorem wellTypedArgsNested_length_eq {Ω : State} {regions : List RegionVar} :
    ∀ {vs : List Val} {τs : List Ty},
      WellTypedArgsNested Ω regions vs τs → vs.length = τs.length
  | _, _, .nil => rfl
  | _, _, .cons _ h => by simp [wellTypedArgsNested_length_eq h]

private theorem list_sum_countBorrowMut_pos {ℓ : Loan} :
    ∀ {vs : List Val}, 1 ≤ (vs.map (Val.countBorrowMut ℓ)).sum →
      ∃ v ∈ vs, 1 ≤ v.countBorrowMut ℓ
  | [], h => by simp at h
  | v :: vs, h => by
    simp only [List.map_cons, List.sum_cons] at h
    by_cases hv : 1 ≤ v.countBorrowMut ℓ
    · exact ⟨v, List.mem_cons_self, hv⟩
    · have hv0 : v.countBorrowMut ℓ = 0 := Nat.lt_one_iff.mp (Nat.lt_of_not_le hv)
      rw [hv0, Nat.zero_add] at h
      obtain ⟨w, hw, hwc⟩ := list_sum_countBorrowMut_pos h
      exact ⟨w, List.mem_cons_of_mem _ hw, hwc⟩

private theorem retUnfoldedValMatch_extra_mk {syms : List RetSymLeafN} {shrs : List RetShrLeafN} :
    ∀ {τ : Ty} {v : Val} {u_pl : LLBC.Val} {hv : DataVal},
      RetUnfoldedValMatch syms shrs τ v u_pl hv →
      (∀ ℓ, v.findSharedLoan? ℓ = none) ∧
      (∀ ℓ, v.containsLoanMut ℓ = Bool.false) ∧
      (∀ σ, v.containsSym σ = Bool.true → ∃ s ∈ syms, s.σ = σ)
  | _, _, _, _, @RetUnfoldedValMatch.sym _ _ _ σ_s _ _ _ _ hm _ _ =>
    ⟨fun _ => rfl, fun _ => rfl, fun σ hc => by
      simp only [Val.containsSym, beq_iff_eq] at hc; subst hc
      obtain ⟨s, hs, hseq⟩ := List.mem_map.mp hm
      injection hseq with h1 _
      exact ⟨s, hs, h1⟩⟩
  | _, _, _, _, .pair h₀ h₁ =>
    let ih₀ := retUnfoldedValMatch_extra_mk h₀
    let ih₁ := retUnfoldedValMatch_extra_mk h₁
    ⟨fun ℓ => by simp [Val.findSharedLoan?, ih₀.1 ℓ, ih₁.1 ℓ],
     fun ℓ => by simp [Val.containsLoanMut, ih₀.2.1 ℓ, ih₁.2.1 ℓ],
     fun σ hc => by
       simp only [Val.containsSym, Bool.or_eq_true] at hc
       exact hc.elim (ih₀.2.2 σ) (ih₁.2.2 σ)⟩
  | _, _, _, _, .borrowShr _ =>
    ⟨fun _ => rfl, fun _ => rfl, fun _ hc => by simp [Val.containsSym] at hc⟩

private theorem mk_expandShrLoansAux_freshSym {Ω : State} {As : List RegionAbs}
    (hfsl_inv : ∀ ℓ w, As.findSome? (fun A => A.vals.findSome? (Val.findSharedLoan? ℓ)) = some w →
      ∀ σ, w.containsSym σ = Bool.true → Ω.FreshSym σ) :
    ∀ (fuel : Nat) (v : Val) (σ : SymId),
      (∀ σ', v.containsSym σ' = Bool.true → Ω.FreshSym σ') →
      (v.expandShrLoansAux As fuel).containsSym σ = Bool.true → Ω.FreshSym σ
  | 0, v, σ, hv, hc => by rw [Val.expandShrLoansAux_zero] at hc; exact hv σ hc
  | fuel + 1, v, σ, hv, hc => by
    induction v with
    | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowRes _ _ | ignored _ =>
      simp [Val.expandShrLoansAux, Val.expandShrLoansStep, Val.containsSym] at hc
    | sym σ' _ =>
      rw [Val.expandShrLoansAux_sym] at hc
      simp only [Val.containsSym, beq_iff_eq] at hc; exact hv σ (hc ▸ by simp [Val.containsSym])
    | symB σ' _ =>
      rw [Val.expandShrLoansAux_symB] at hc
      simp only [Val.containsSym, beq_iff_eq] at hc; exact hv σ (hc ▸ by simp [Val.containsSym])
    | left v₀ _ ih =>
      rw [Val.expandShrLoansAux_left] at hc
      exact ih (fun σ' h => hv σ' (by simpa [Val.containsSym] using h)) hc
    | right v₀ _ ih =>
      rw [Val.expandShrLoansAux_right] at hc
      exact ih (fun σ' h => hv σ' (by simpa [Val.containsSym] using h)) hc
    | pair v₀ v₁ ih₀ ih₁ =>
      rw [Val.expandShrLoansAux_pair] at hc
      simp only [Val.containsSym, Bool.or_eq_true] at hc
      exact hc.elim
        (ih₀ (fun σ' h => hv σ' (by simp [Val.containsSym, h])))
        (ih₁ (fun σ' h => hv σ' (by simp [Val.containsSym, h])))
    | borrowMut _ v₀ ih =>
      rw [Val.expandShrLoansAux_borrowMut] at hc
      exact ih (fun σ' h => hv σ' (by simpa [Val.containsSym] using h)) hc
    | loanShr _ v₀ ih =>
      rw [Val.expandShrLoansAux_loanShr] at hc
      exact ih (fun σ' h => hv σ' (by simpa [Val.containsSym] using h)) hc
    | borrowShr ℓ₀ _ =>
      cases hfs : As.findSome? (fun A => A.vals.findSome? (Val.findSharedLoan? ℓ₀)) with
      | none =>
        rw [Val.expandShrLoansAux_borrowShr_of_none hfs] at hc; simp [Val.containsSym] at hc
      | some w =>
        rw [Val.expandShrLoansAux_borrowShr_of_some hfs] at hc
        exact mk_expandShrLoansAux_freshSym hfsl_inv fuel w σ (hfsl_inv ℓ₀ w hfs) hc

omit [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem mkCallNested_shr_vin_props
    {retTy : Ty} {v_out : Val} {A_out : RegionVar → List Val × List AbsProj}
    {P_out : RegionVar → List AbsProj} {v_ret_llbc : LLBC.Val} {hv_ret : DataVal}
    {shrRets : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val)}
    {muts : List RetMutLeafN} {shrs : List RetShrLeafN}
    {syms : List RetSymLeafN} {symBs : List RetSymBLeafN}
    (hb : RetOutBundleNested retTy v_out A_out P_out v_ret_llbc hv_ret shrRets muts shrs syms symBs) :
    ∀ e ∈ shrs,
      (∀ ℓ, e.v_in.findSharedLoan? ℓ = none) ∧
      (∀ ℓ, e.v_in.containsLoanMut ℓ = Bool.false) ∧
      (∀ σ, e.v_in.containsSym σ = Bool.true → ∃ s ∈ syms, s.σ = σ) := fun e he => by
  have hsm := hb.shr_match e he
  cases hu : e.isUnfolded
  · simp only [hu, Bool.false_eq_true, ↓reduceIte] at hsm
    rw [hsm.1]
    refine ⟨fun _ => by dsimp only [Val.mkSym]; split <;> rfl,
      fun _ => by dsimp only [Val.mkSym]; split <;> rfl,
      fun σ hc => ?_⟩
    obtain ⟨s, hs, hseq⟩ := List.mem_map.mp hsm.2.2.2.2.1
    injection hseq with h1 _
    have hσ : σ = e.σ := by
      dsimp only [Val.mkSym] at hc
      cases hbor : e.τ.hasBorrows <;>
        simp only [hbor, ↓reduceIte, Bool.false_eq_true, Val.containsSym, beq_iff_eq] at hc <;>
        exact hc
    exact ⟨s, hs, h1.trans hσ.symm⟩
  · simp only [hu, ↓reduceIte] at hsm
    exact retUnfoldedValMatch_extra_mk hsm.2.2.2.2

omit [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem mkCallNested_pure1_state_wf
    {Ω₀ Ω_n Ω_abs Ω' : State} {dest : Place} {h : Hole} {u : Unnamed}
    {fd : FunDecl} {args : List Operand} {argVals : List Val} {As : List RegionAbs} {v_out v_p : Val}
    (hΩ₀ : PartialStateWF Ω₀) (hu₀ : Ω₀.UniqueLoanShr) (hclean₀ : Ω₀.LoanShrClean)
    (hebor₀ : Ω₀.EnvBorrowsHaveLoan) (hsbor₀ : Ω₀.SharedLoansBorrowsHaveLoan)
    (hproj₀ : StateProjWF Ω₀) (hwaits₀ : Ω₀.WaitsOnWF) (hpend₀ : Ω₀.PendingProjWF)
    (hslot₀ : Ω₀.PendingProjSlotWF)
    (habs_nr₀ : ∀ A ∈ Ω₀.abs, ∀ w ∈ A.vals, absValNoNestedRef w = Bool.true)
    (hparams_noRef : ∀ τ ∈ fd.params.map Prod.snd, τ.noRefInRef = Bool.true)
    (hnsum : (fd.params.map Prod.snd).all Ty.noNestedMutInSum = Bool.true)
    (hndR : fd.regions.Nodup) (hret_regs : ∀ ρ ∈ fd.retTy.nonStaticRegions, ρ ∈ fd.regions)
    (hws2 : wellShapedNested2Sig fd.regions (fd.params.map Prod.snd) fd.retTy = Bool.true)
    (hargs : EvalArgs .llbcSharp Ω₀ args argVals Ω_n)
    (hinst : InstSig Ω_n fd.regions (fd.params.map Prod.snd) argVals fd.retTy As v_out)
    (habs : Ω_abs = Ω_n.pushAbsList As)
    (hres : ResolvePlace Ω_abs .mut dest h) (hlook : Ω_abs.lookup h = some v_p)
    (hupd : Ω_abs.update h v_out = some Ω') (hfresh : Ω' (.unnamed u) = none) :
    PartialStateWF (Ω'.set (.unnamed u) v_p) ∧
    (Ω'.set (.unnamed u) v_p).UniqueLoanShr ∧
    (Ω'.set (.unnamed u) v_p).LoanShrClean ∧
    (Ω'.set (.unnamed u) v_p).EnvBorrowsHaveLoan ∧
    (Ω'.set (.unnamed u) v_p).SharedLoansBorrowsHaveLoan ∧
    StateProjWF (Ω'.set (.unnamed u) v_p) ∧
    (Ω'.set (.unnamed u) v_p).WaitsOnWF ∧
    (Ω'.set (.unnamed u) v_p).PendingProjWF ∧
    (Ω'.set (.unnamed u) v_p).PendingProjSlotWF ∧
    (∀ A ∈ (Ω'.set (.unnamed u) v_p).abs, ∀ w ∈ A.vals, absValNoNestedRef w = Bool.true) := by
  have ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, _⟩ :=
    callSymbolic_full_wf_nl hΩ₀ hu₀ hclean₀ hebor₀ hsbor₀ hproj₀ hwaits₀ hpend₀ hslot₀ habs_nr₀
      hargs hinst hndR hret_regs hws2 (fun _ => hparams_noRef) (fun _ => hnsum) habs hres hlook hupd hfresh
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩

omit [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem mkCallNested_pure1_lext
    {L_ext : Loan → Option LLBC.Loan} {Ω₀ Ω_n Ω_abs Ω' : State}
    {dest : Place} {h : Hole} {u : Unnamed} {fd : FunDecl}
    {args : List Operand} {argVals : List Val} {As : List RegionAbs}
    {v_out v_p : Val} {v_ret_llbc : LLBC.Val} {hv_ret : DataVal}
    {shrRets : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val)}
    {absIds pipeIds : List AbsId}
    {A_in A_out : RegionVar → List Val × List AbsProj}
    {A_in_dir A_in_nest : RegionVar → List Val}
    {P_in P_out : RegionVar → List AbsProj}
    {pipeChildTys : RegionVar → List DataTy}
    {outerEdgeTys : RegionVar → RegionVar → List DataTy}
    {noPureShr : Bool} {staticId : AbsId}
    {muts : List RetMutLeafN} {shrs : List RetShrLeafN}
    {syms : List RetSymLeafN} {symBs : List RetSymBLeafN}
    (hL_ext_dom0 : ∀ ℓ ℓ_pl, L_ext ℓ = some ℓ_pl → Ω₀.containsLoan ℓ)
    (hargs : EvalArgs .llbcSharp Ω₀ args argVals Ω_n)
    (hwt_args : WellTypedArgsNested Ω_n fd.regions argVals (fd.params.map Prod.snd))
    (hpin_nested : ∀ ρ ∈ fd.regions, ProjInputsNested Ω_n ρ argVals (fd.params.map Prod.snd)
      (A_in_dir ρ) (A_in_nest ρ) (A_in ρ).2 (P_in ρ))
    (hA_in_vals : ∀ ρ ∈ fd.regions, (A_in ρ).1 = A_in_dir ρ ++ A_in_nest ρ)
    (hpout_nested : ProjOutputNested Ω_n fd.retTy v_out A_out P_out)
    (hno_loan_share : ∀ v ∈ argVals, ∀ ℓ,
      v_out.containsLoan ℓ = Bool.true ∨ AbsMap.containsLoan A_out ℓ → v.containsLoan ℓ = Bool.false)
    (hAs_eq : As = buildNestedAbsList fd.regions
      (nestedInnerRegionsOf fd.regions (fd.params.map Prod.snd) fd.retTy)
      absIds pipeIds (outerRegionsOfInnerTys (fd.params.map Prod.snd) fd.retTy)
      (fun _ => []) (fun ρ => P_in ρ ++ P_out ρ)
      (fun ρ => (A_in ρ).1 ++ (A_out ρ).1) (fun ρ => (A_in ρ).2 ++ (A_out ρ).2)
      pipeChildTys outerEdgeTys noPureShr ++ mkStaticOutAbs staticId (A_out staticRegion).1)
    (hb : RetOutBundleNested fd.retTy v_out A_out P_out v_ret_llbc hv_ret shrRets muts shrs syms symBs)
    (hm_info : ∀ m ∈ muts, m.ρ ∈ fd.retTy.allRegions ∧ Ω_n.FreshLoan m.ℓ_out)
    (he_info : ∀ e ∈ shrs, e.ρ ∈ fd.retTy.allRegions ∧ Ω_n.FreshLoan e.ℓ_out)
    (habs : Ω_abs = Ω_n.pushAbsList As)
    (hres : ResolvePlace Ω_abs .mut dest h) (hlook : Ω_abs.lookup h = some v_p)
    (hupd : Ω_abs.update h v_out = some Ω') (hfresh : Ω' (.unnamed u) = none) :
    (∀ ℓ ℓ_pl, L_ext ℓ = some ℓ_pl → ℓ ∉ muts.map RetMutLeafN.ℓ_out ++ shrs.map RetShrLeafN.ℓ_out) ∧
    (∀ ℓ ℓ_pl, L_ext ℓ = some ℓ_pl → (Ω'.set (.unnamed u) v_p).containsLoan ℓ) := by
  have hL_ext_not := callSymbolic_L_ext_not_nl hargs hL_ext_dom0 hpout_nested hb
    (fun m hm => (hm_info m hm).2) (fun e he => (he_info e he).2) hno_loan_share
  let nestedInner := nestedInnerRegionsOf fd.regions (fd.params.map Prod.snd) fd.retTy
  let outerOf := outerRegionsOfInnerTys (fd.params.map Prod.snd) fd.retTy
  have hAs_cov : ∀ v ∈ argVals, ∀ ℓ, v.containsLoan ℓ = Bool.true →
      Ω_n.containsLoan ℓ ∨ ∃ A ∈ As, ∃ w ∈ A.vals, w.containsLoan ℓ = Bool.true := by
    intro v hv ℓ hvc
    rcases wellTypedArgsNested_projInputs_containsLoan_nl hwt_args hv hvc with hΩn | ⟨r, hr, hpi⟩
    · exact .inl hΩn
    · obtain ⟨u_fl, hu_fl, hu_c⟩ := hpi (A_in_dir r) (A_in_nest r) (A_in r).2 (P_in r) (hpin_nested r hr)
      obtain ⟨w, hw, hu_mem⟩ := List.mem_flatMap.mp hu_fl
      have hwc : w.containsLoan ℓ = Bool.true := val_containsLoan_of_mem_flattenProjInput hu_mem hu_c
      have hmem_main : ∃ A ∈ As, A.vals = (A_in r).1 ++ (A_out r).1 := by
        let id_m := (lookupRegionAbsId? (absIds.zip fd.regions) r).getD 0
        let id_p := (lookupRegionAbsId? (pipeIds.zip nestedInner) r).getD 0
        by_cases hc : nestedInner.contains r = Bool.true
        · refine ⟨RegionAbs.mk id_m [r] ((A_in r).1 ++ (A_out r).1) ((A_in r).2 ++ (A_out r).2) [id_p] [] noPureShr, ?_, rfl⟩
          rw [hAs_eq]; apply List.mem_append_left
          dsimp only [buildNestedAbsList]; refine List.mem_flatMap.mpr ⟨r, hr, ?_⟩
          split
          · exact List.mem_cons_of_mem _ List.mem_cons_self
          · rename_i hc'; exact absurd hc hc'
        · let outEdges := (nestedInner.filter (fun r_in => (outerOf r_in).contains r)).filterMap fun r_in =>
            (lookupRegionAbsId? (pipeIds.zip nestedInner) r_in).map fun id_p => (id_p, outerEdgeTys r r_in)
          refine ⟨RegionAbs.mk id_m [r] ((A_in r).1 ++ (A_out r).1) ((A_in r).2 ++ (A_out r).2) [] outEdges noPureShr, ?_, rfl⟩
          rw [hAs_eq]; apply List.mem_append_left
          dsimp only [buildNestedAbsList]; refine List.mem_flatMap.mpr ⟨r, hr, ?_⟩
          split
          · rename_i hc'; exact absurd hc' hc
          · exact List.mem_cons_self
      obtain ⟨A, hA, hA_vals⟩ := hmem_main
      exact .inr ⟨A, hA, w, hA_vals ▸ List.mem_append_left _ (hA_in_vals r hr ▸ hw), hwc⟩
  exact ⟨hL_ext_not, callSymbolic_L_ext_dom_final_nl hargs hAs_cov habs hres hlook hupd hfresh hL_ext_dom0⟩

omit [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem mkCallNested_pure1_as_exp
    {Ω_n : State} {ρ_backs : SemEnv Eff} {fd : FunDecl}
    {argVals : List Val} {As : List RegionAbs}
    {v_out : Val} {v_ret_llbc : LLBC.Val} {hv_ret : DataVal}
    {shrRets : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val)}
    {absIds pipeIds : List AbsId}
    {A_in A_out : RegionVar → List Val × List AbsProj}
    {A_in_dir A_in_nest : RegionVar → List Val}
    {P_in P_out : RegionVar → List AbsProj}
    {pipeChildTys : RegionVar → List DataTy}
    {outerEdgeTys : RegionVar → RegionVar → List DataTy}
    {noPureShr : Bool} {staticId : AbsId}
    {muts : List RetMutLeafN} {shrs : List RetShrLeafN}
    {syms : List RetSymLeafN} {symBs : List RetSymBLeafN}
    (hndR : fd.regions.Nodup) (hnoStaticReg : fd.regions.contains staticRegion = Bool.false)
    (hret_regs : ∀ ρ ∈ fd.retTy.nonStaticRegions, ρ ∈ fd.regions)
    (hinst : InstSig Ω_n fd.regions (fd.params.map Prod.snd) argVals fd.retTy As v_out)
    (hpin_nested : ∀ r ∈ fd.regions, ProjInputsNested Ω_n r argVals (fd.params.map Prod.snd)
      (A_in_dir r) (A_in_nest r) (A_in r).2 (P_in r))
    (hA_in_vals : ∀ r ∈ fd.regions, (A_in r).1 = A_in_dir r ++ A_in_nest r)
    (hpout_nested : ProjOutputNested Ω_n fd.retTy v_out A_out P_out)
    (hAs_eq : As = buildNestedAbsList fd.regions
      (nestedInnerRegionsOf fd.regions (fd.params.map Prod.snd) fd.retTy)
      absIds pipeIds (outerRegionsOfInnerTys (fd.params.map Prod.snd) fd.retTy)
      (fun _ => []) (fun r => P_in r ++ P_out r)
      (fun r => (A_in r).1 ++ (A_out r).1) (fun r => (A_in r).2 ++ (A_out r).2)
      pipeChildTys outerEdgeTys noPureShr ++ mkStaticOutAbs staticId (A_out staticRegion).1)
    (hb : RetOutBundleNested fd.retTy v_out A_out P_out v_ret_llbc hv_ret shrRets muts shrs syms symBs)
    (he_info : ∀ e ∈ shrs, e.ρ ∈ fd.retTy.allRegions ∧ Ω_n.FreshLoan e.ℓ_out)
    (hs_info : ∀ s ∈ syms, Ω_n.FreshSym s.σ) :
    let ρ_abs : SemEnv Eff := SemEnv.bindValSyms (v_out.expandShrLoans As) hv_ret ρ_backs
    (∀ A ∈ As, A.vals = [] ∨ (∃ r, A.vals = (A_out r).1) ∨ ∃ r ∈ fd.regions, A.vals = (A_in r).1 ++ (A_out r).1) ∧
    (∀ e ∈ shrs, As.findSome? (fun A => A.vals.findSome? (Val.findSharedLoan? e.ℓ_out)) = some e.v_in) ∧
    (∀ e ∈ shrs, (Ω_n.pushAbsList As).findSharedLoanVal? e.ℓ_out = some e.v_in) ∧
    (∀ ℓ, ℓ ∉ shrs.map RetShrLeafN.ℓ_out → (Ω_n.pushAbsList As).findSharedLoanVal? ℓ = Ω_n.findSharedLoanVal? ℓ) ∧
    (valAllSymBs (v_out.expandShrLoans As)).Perm
      (valAllSymBs v_out ++ As.flatMap (fun A => A.vals.flatMap valAllSymBs)) ∧
    (∀ σ, (v_out.expandShrLoans As).containsSym σ = Bool.true → Ω_n.FreshSym σ) ∧
    (valAllSymBs (v_out.expandShrLoans As)).Perm (symBs.map RetSymBLeafN.σ) ∧
    (∀ b ∈ symBs, Ω_n.FreshSym b.σ) ∧
    (shrRets.map fun x => (x.2.1, x.2.2.1.toShrFrac, x.2.2.2)).Perm
      ((shrs.map fun e => (e.ℓ_pl, e.q.toShrFrac, e.u_pl)) ++
       ((symBs.flatMap RetSymBLeafN.shrRets).map fun x => (x.2.1, x.2.2.1.toShrFrac, x.2.2.2))) ∧
    (∀ s ∈ syms, ρ_abs.vars.lookup? (.sym s.σ) = some s.hv) ∧
    (As.map RegionAbs.absId).Nodup ∧
    (∀ A ∈ As, A.absId ∉ Ω_n.abs.map RegionAbs.absId) ∧
    (∀ ℓ, (∃ A ∈ As, A.containsLoanShr ℓ = Bool.true) ↔ ℓ ∈ shrs.map RetShrLeafN.ℓ_out) ∧
    (∀ r ∈ fd.regions, ∀ w ∈ (A_in r).1, ∀ σ τ, valContainsSymWithTy w σ τ = Bool.false) := by
  intro ρ_abs
  let paramTys := fd.params.map Prod.snd
  let nestedInner := nestedInnerRegionsOf fd.regions paramTys fd.retTy
  let outerOf := outerRegionsOfInnerTys paramTys fd.retTy
  have hAs_shape : ∀ A ∈ As, A.vals = [] ∨ (∃ r, A.vals = (A_out r).1) ∨
      ∃ r ∈ fd.regions, A.vals = (A_in r).1 ++ (A_out r).1 := by
    intro A hA; rw [hAs_eq] at hA
    rcases List.mem_append.mp hA with hA_fin | hA_st
    · dsimp only [buildNestedAbsList] at hA_fin
      obtain ⟨r, hr, hAr⟩ := List.mem_flatMap.mp hA_fin
      split at hAr
      · rcases List.mem_cons.mp hAr with rfl | hAr'
        · exact .inl rfl
        · rcases List.mem_cons.mp hAr' with rfl | hnil
          · exact .inr (.inr ⟨r, hr, rfl⟩)
          · cases hnil
      · rcases List.mem_cons.mp hAr with rfl | hnil
        · exact .inr (.inr ⟨r, hr, rfl⟩)
        · cases hnil
    · obtain ⟨_, rfl⟩ := mem_mkStaticOutAbs hA_st
      exact .inr (.inl ⟨staticRegion, rfl⟩)
  have hexists_shr_As : ∀ e ∈ shrs, ∃ A ∈ As, Val.loanShr e.ℓ_out e.v_in ∈ A.vals := fun e he => by
    have hw_out : Val.loanShr e.ℓ_out e.v_in ∈ (A_out e.ρ).1 :=
      (hb.out_mem e.ρ _).mpr (.inl ⟨e, he, rfl, rfl⟩)
    rcases List.mem_append.mp (mem_append_staticRegion_of_nonStaticRegions hret_regs e.ρ (he_info e he).1) with heρ | hst
    · let id_m := (lookupRegionAbsId? (absIds.zip fd.regions) e.ρ).getD 0
      let id_p := (lookupRegionAbsId? (pipeIds.zip nestedInner) e.ρ).getD 0
      by_cases hc : nestedInner.contains e.ρ = Bool.true
      · refine ⟨RegionAbs.mk id_m [e.ρ] ((A_in e.ρ).1 ++ (A_out e.ρ).1) ((A_in e.ρ).2 ++ (A_out e.ρ).2) [id_p] [] noPureShr, ?_,
          List.mem_append_right _ hw_out⟩
        rw [hAs_eq]; apply List.mem_append_left
        dsimp only [buildNestedAbsList]; refine List.mem_flatMap.mpr ⟨e.ρ, heρ, ?_⟩
        split
        · exact List.mem_cons_of_mem _ List.mem_cons_self
        · rename_i hc'; exact absurd hc hc'
      · let outEdges := (nestedInner.filter (fun r_in => (outerOf r_in).contains e.ρ)).filterMap fun r_in =>
          (lookupRegionAbsId? (pipeIds.zip nestedInner) r_in).map fun id_p => (id_p, outerEdgeTys e.ρ r_in)
        refine ⟨RegionAbs.mk id_m [e.ρ] ((A_in e.ρ).1 ++ (A_out e.ρ).1) ((A_in e.ρ).2 ++ (A_out e.ρ).2) [] outEdges noPureShr, ?_,
          List.mem_append_right _ hw_out⟩
        rw [hAs_eq]; apply List.mem_append_left
        dsimp only [buildNestedAbsList]; refine List.mem_flatMap.mpr ⟨e.ρ, heρ, ?_⟩
        split
        · rename_i hc'; exact absurd hc' hc
        · exact List.mem_cons_self
    · rw [List.mem_singleton.mp hst] at hw_out
      have hne_st : ((A_out staticRegion).1).isEmpty = Bool.false := by
        cases hlst : (A_out staticRegion).1 with
        | nil => rw [hlst] at hw_out; cases hw_out
        | cons _ _ => rfl
      exact ⟨{ absId := staticId, regions := [staticRegion], vals := (A_out staticRegion).1, projs := [] },
        hAs_eq ▸ List.mem_append_right _ (by simp [mkStaticOutAbs, hne_st]), hw_out⟩
  have hin_clean : ∀ r ∈ fd.regions, ∀ w ∈ (A_in r).1, ∀ ℓ, w.findSharedLoan? ℓ = none :=
    fun r hr w hw ℓ => (projInputsNested_vals_clean (hpin_nested r hr)).1 w
      (hA_in_vals r hr ▸ hw) |>.2.1 ℓ
  have he_vin_props := mkCallNested_shr_vin_props hb
  have honly_shr_As : ∀ A ∈ As, ∀ w ∈ A.vals,
      (∀ ℓ, w.findSharedLoan? ℓ = none) ∨ ∃ e ∈ shrs, w = .loanShr e.ℓ_out e.v_in := by
    intro A hA w hw
    rcases hAs_shape A hA with hnil | ⟨r, hvals⟩ | ⟨r, hr, hvals⟩
    · rw [hnil] at hw; cases hw
    · rw [hvals] at hw
      rcases (hb.out_mem r w).mp hw with ⟨e, he, _, rfl⟩ | ⟨_, _, _, rfl⟩
      · exact .inr ⟨e, he, rfl⟩
      · exact .inl fun _ => rfl
    · rw [hvals] at hw
      rcases List.mem_append.mp hw with hw_in | hw_out
      · exact .inl (hin_clean r hr w hw_in)
      · rcases (hb.out_mem r w).mp hw_out with ⟨e, he, _, rfl⟩ | ⟨_, _, _, rfl⟩
        · exact .inr ⟨e, he, rfl⟩
        · exact .inl fun _ => rfl
  obtain ⟨h_exp_bind_1, hfsl_mem, hfsl_not, hfsl_shrs_full⟩ :=
    findSharedLoanVal?_pushAbsList_general Ω_n As shrs RetShrLeafN.ℓ_out RetShrLeafN.v_in
      (fun e he => (he_info e he).2) hb.shrs_out_nodup (fun e he => (he_vin_props e he).1)
      hexists_shr_As honly_shr_As
  have hperm_exp_split : (valAllSymBs (v_out.expandShrLoans As)).Perm
      (valAllSymBs v_out ++ As.flatMap (fun A => A.vals.flatMap valAllSymBs)) := by
    let regions' := fd.regions ++ [staticRegion]
    have hndR' : regions'.Nodup := nodup_append_staticRegion hndR hnoStaticReg
    have hret_regs' := mem_append_staticRegion_of_nonStaticRegions hret_regs
    have h1 := projOutputNested_valAllSymBs_expandShrLoans_perm hndR' hpout_nested hret_regs'
      fun r _ ℓ w hw => by
        rcases (hb.out_mem r (.loanShr ℓ w)).mp hw with ⟨e, he, _, hweq⟩ | ⟨_, _, _, hfalse⟩
        · injection hweq with hℓeq hweq'; subst hℓeq; rw [hweq']; exact h_exp_bind_1 e he
        · cases hfalse
    have h2 := perm_buildNestedAbsList_main_vals_symBs (regions := fd.regions) (nestedInner := nestedInner)
      (absIds := absIds) (pipeIds := pipeIds) (outerOf := outerOf)
      (A_in := A_in) (A_out := A_out) (P_in := P_in) (P_out := P_out)
      (pipeChildTys := pipeChildTys) (outerEdgeTys := outerEdgeTys) (noPureShr := noPureShr)
      (fun r hr => List.flatMap_eq_nil_iff.mpr fun w hw =>
        (projInputsNested_vals_clean (hpin_nested r hr)).1 w (hA_in_vals r hr ▸ hw) |>.1)
    have h2' : (As.flatMap (fun A => A.vals.flatMap valAllSymBs)).Perm
        (regions'.flatMap fun r => (A_out r).1.flatMap valAllSymBs) := by
      rw [hAs_eq, List.flatMap_append, flatMap_vals_symBs_mkStaticOutAbs]
      simp only [regions', List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
      exact h2.append .rfl
    exact h1.trans (.append .rfl h2'.symm)
  have h_exp_fresh : ∀ σ, (v_out.expandShrLoans As).containsSym σ = Bool.true → Ω_n.FreshSym σ := by
    intro σ hc
    refine mk_expandShrLoansAux_freshSym (fun ℓ w hfind σ' hcw => ?_)
      (absListLoanShrCount As + 1) v_out σ (projOutputNested_containsSym_fresh_nl hpout_nested).1 hc
    obtain ⟨e, he, _, rfl⟩ := hfsl_shrs_full ℓ w hfind
    obtain ⟨s, hs, rfl⟩ := (he_vin_props e he).2.2 σ' hcw
    exact hs_info s hs
  have hsymBs_perm : (valAllSymBs (v_out.expandShrLoans As)).Perm (symBs.map RetSymBLeafN.σ) :=
    hb.valAllSymBs_perm As h_exp_bind_1
  have hsymBs_fresh : ∀ b ∈ symBs, Ω_n.FreshSym b.σ := fun b hb_m => by
    have hm : b.σ ∈ valAllSymBs (v_out.expandShrLoans As) :=
      hsymBs_perm.mem_iff.mpr (List.mem_map.mpr ⟨b, hb_m, rfl⟩)
    exact h_exp_fresh b.σ (val_containsSym_of_mem_valAllSymBs hm)
  have hperm_rets : (shrRets.map fun x => (x.2.1, x.2.2.1.toShrFrac, x.2.2.2)).Perm
      ((shrs.map fun e => (e.ℓ_pl, e.q.toShrFrac, e.u_pl)) ++
       ((symBs.flatMap RetSymBLeafN.shrRets).map fun x => (x.2.1, x.2.2.1.toShrFrac, x.2.2.2))) := by
    simpa [List.map_append, List.map_map, Function.comp_def] using
      (hb.shrRets_perm.map fun x => (x.2.1, x.2.2.1.toShrFrac, x.2.2.2))
  have hbind_sy : ∀ s ∈ syms, ρ_abs.vars.lookup? (.sym s.σ) = some s.hv :=
    (hb.bind_syms As ρ_backs.vars h_exp_bind_1).1
  have hAs_nd : (As.map RegionAbs.absId).Nodup := InstSig.abs_nodup hinst
  have hAs_fresh : ∀ A ∈ As, A.absId ∉ Ω_n.abs.map RegionAbs.absId := fun A hA hm => by
    obtain ⟨B, hB, hBid⟩ := List.mem_map.mp hm
    exact InstSig.freshAbs hinst A hA ⟨B, hB, hBid⟩
  have hAs_ls_iff : ∀ ℓ, (∃ A ∈ As, A.containsLoanShr ℓ = Bool.true) ↔ ℓ ∈ shrs.map RetShrLeafN.ℓ_out := by
    intro ℓ; constructor
    · rintro ⟨A, hA, hc⟩
      have hout_ls : ∀ {r : RegionVar} {w : Val}, w ∈ (A_out r).1 → w.containsLoanShr ℓ = Bool.true →
          ℓ ∈ shrs.map RetShrLeafN.ℓ_out := by
        intro r w hw hc'
        rcases (hb.out_mem r w).mp hw with ⟨e, he, _, rfl⟩ | ⟨_, _, _, rfl⟩
        · simp only [Val.containsLoanShr, Bool.or_eq_true, beq_iff_eq] at hc'
          rcases hc' with rfl | hsub
          · exact List.mem_map_of_mem he
          · have hsm := hb.shr_match e he
            cases hu : e.isUnfolded
            · simp only [hu, Bool.false_eq_true, ↓reduceIte] at hsm
              rw [hsm.1] at hsub; dsimp only [Val.mkSym] at hsub
              cases hbor : e.τ.hasBorrows <;>
                simp only [hbor, ↓reduceIte, Bool.false_eq_true, Val.containsLoanShr] at hsub <;>
                cases hsub
            · simp only [hu, ↓reduceIte] at hsm
              rw [(RetUnfoldedValMatch.valProps hsm.2.2.2.2).1 ℓ] at hsub; cases hsub
        · cases hc'
      rcases hAs_shape A hA with hnil | ⟨r, hvals⟩ | ⟨r, hr, hvals⟩
      · simp [RegionAbs.containsLoanShr, hnil] at hc
      · simp only [RegionAbs.containsLoanShr, hvals, List.any_eq_true] at hc
        obtain ⟨w, hw, hc'⟩ := hc
        exact hout_ls hw hc'
      · simp only [RegionAbs.containsLoanShr, hvals, List.any_append, Bool.or_eq_true, List.any_eq_true] at hc
        rcases hc with ⟨w, hw, hc'⟩ | ⟨w, hw, hc'⟩
        · have hcf := (projInputsNested_vals_clean (hpin_nested r hr)).1 w
            (hA_in_vals r hr ▸ hw) |>.2.2.1 ℓ
          rw [hcf] at hc'; cases hc'
        · exact hout_ls hw hc'
    · intro hm
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hm
      obtain ⟨A, hA, hw⟩ := hexists_shr_As e he
      exact ⟨A, hA, List.any_eq_true.mpr ⟨.loanShr e.ℓ_out e.v_in, hw, by simp [Val.containsLoanShr]⟩⟩
  have hA_in_clean : ∀ r ∈ fd.regions, ∀ w ∈ (A_in r).1, ∀ σ τ, valContainsSymWithTy w σ τ = Bool.false :=
    fun r hr w hw σ τ => nested_projInputs_no_symWithTy (hpin_nested r hr) w (hA_in_vals r hr ▸ hw) σ τ
  exact ⟨hAs_shape, h_exp_bind_1, hfsl_mem, hfsl_not, hperm_exp_split, h_exp_fresh,
    hsymBs_perm, hsymBs_fresh, hperm_rets, hbind_sy, hAs_nd, hAs_fresh, hAs_ls_iff, hA_in_clean⟩

omit [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem mkCallNested_pure1_overrides
    {L_ext : Loan → Option LLBC.Loan} {L : Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx}
    {Ω_n : State} {fd : FunDecl} {argVals : List Val}
    {A_in A_out : RegionVar → List Val × List AbsProj}
    {A_in_dir A_in_nest : RegionVar → List Val} {P_in P_out : RegionVar → List AbsProj}
    {v_out : Val} {v_ret_llbc : LLBC.Val} {hv_ret : DataVal}
    {shrRets : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val)}
    {inShrs : List (RegionVar × Loan × PosFrac × LLBC.Val)}
    {muts : List RetMutLeafN} {shrs : List RetShrLeafN}
    {syms : List RetSymLeafN} {symBs : List RetSymBLeafN}
    {L' : Loan → LLBC.Loan} {S' : ShrCtx} {S_sym_in S_sym' : SymCtx}
    (hL' : L' = overrideLoanMapN L (muts.map (fun m => (m.ℓ_out, m.ℓ_pl)) ++ shrs.map (fun e => (e.ℓ_out, e.ℓ_pl))))
    (hS' : S' = overrideShrCtxN S shrs)
    (hS_sym_in : ∀ σ, (Ω_n.FreshSym σ → S_sym_in σ = none) ∧ (¬ Ω_n.FreshSym σ → S_sym_in σ = S_sym σ))
    (hS_sym' : S_sym' = overrideSymCtxN S_sym symBs)
    (hsub_ni : ∀ r ∈ nestedInnerRegionsOf fd.regions (fd.params.map Prod.snd) fd.retTy, r ∈ fd.regions)
    (hpin_nested : ∀ r ∈ fd.regions, ProjInputsNested Ω_n r argVals (fd.params.map Prod.snd)
      (A_in_dir r) (A_in_nest r) (A_in r).2 (P_in r))
    (hpart_ok : InstSig.projPartitionOk Ω_n (fd.regions.flatMap (fun ρ => (A_in ρ).2)) = Bool.true)
    (hno_loan_share : ∀ v ∈ argVals, ∀ ℓ,
      v_out.containsLoan ℓ = Bool.true ∨ AbsMap.containsLoan A_out ℓ → v.containsLoan ℓ = Bool.false)
    (hb : RetOutBundleNested fd.retTy v_out A_out P_out v_ret_llbc hv_ret shrRets muts shrs syms symBs)
    (hm_info : ∀ m ∈ muts, m.ρ ∈ fd.retTy.allRegions ∧ Ω_n.FreshLoan m.ℓ_out)
    (he_info : ∀ e ∈ shrs, e.ρ ∈ fd.retTy.allRegions ∧ Ω_n.FreshLoan e.ℓ_out)
    (hsymBs_fresh : ∀ b ∈ symBs, Ω_n.FreshSym b.σ)
    (hL_ext_not : ∀ ℓ ℓ_pl, L_ext ℓ = some ℓ_pl → ℓ ∉ muts.map RetMutLeafN.ℓ_out ++ shrs.map RetShrLeafN.ℓ_out)
    (hin_shr_info : ∀ x ∈ inShrs, x.1 ∈ fd.regions ∧ Ω_n.containsLoanShr x.2.1 ∧
      ∃ hv_s, S x.2.1 = some (x.2.2.2, hv_s)) :
    (∀ ℓ, Ω_n.containsLoan ℓ → L' ℓ = L ℓ) ∧
    (∀ ℓ, Ω_n.containsLoan ℓ → S' ℓ = S ℓ) ∧
    (∀ ℓ, ℓ ∉ shrs.map RetShrLeafN.ℓ_out → S' ℓ = S ℓ) ∧
    (∀ m ∈ muts, L' m.ℓ_out = m.ℓ_pl) ∧
    (∀ e ∈ shrs, L' e.ℓ_out = e.ℓ_pl) ∧
    (∀ e ∈ shrs, S' e.ℓ_out = some (e.u_pl, e.hv)) ∧
    (∀ σ, σ ∉ symBs.map RetSymBLeafN.σ → S_sym' σ = S_sym σ) ∧
    (∀ b ∈ symBs, S_sym' b.σ = some b.real) ∧
    (∀ σ r_old, S_sym_in σ = some r_old → S_sym' σ = some r_old) ∧
    (∀ r ∈ fd.regions, ∀ p ∈ (A_in_dir r).flatMap activeBorrowMutTys, L' p.1 = L p.1) ∧
    (∀ r ∈ fd.regions, ∀ p ∈ (A_in_nest r).flatMap activeBorrowMutTys, L' p.1 = L p.1) ∧
    (∀ r ∈ nestedInnerRegionsOf fd.regions (fd.params.map Prod.snd) fd.retTy,
      ∀ p ∈ P_in r, ∀ ℓ τ, p = .pendingProjLoans ℓ τ [r] → L' ℓ = L ℓ) ∧
    (∀ x ∈ inShrs, L' x.2.1 = L x.2.1) ∧
    (∀ x ∈ inShrs, ∃ hv, S' x.2.1 = some (x.2.2.2, hv)) ∧
    (∀ r ∈ fd.regions, ∀ p ∈ (A_in r).2, S_sym_in p.symId = S_sym p.symId) ∧
    (∀ ℓ ℓ_pl, L_ext ℓ = some ℓ_pl → L' ℓ = L ℓ) ∧
    (∀ ℓ ℓ_pl, L_ext ℓ = some ℓ_pl → ℓ ∉ shrs.map RetShrLeafN.ℓ_out) := by
  subst hL' hS' hS_sym'
  let nestedInner := nestedInnerRegionsOf fd.regions (fd.params.map Prod.snd) fd.retTy
  have hmuts_shrs_disj : ∀ m ∈ muts, ∀ e ∈ shrs, m.ℓ_out ≠ e.ℓ_out := hb.out_mut_shr_disj
  have hL'_pairs_nd : ((muts.map (fun m => (m.ℓ_out, m.ℓ_pl)) ++
      shrs.map (fun e => (e.ℓ_out, e.ℓ_pl))).map Prod.fst).Nodup := by
    rw [List.map_append, List.map_map, List.map_map]
    refine List.nodup_append.mpr ⟨hb.muts_out_nodup, hb.shrs_out_nodup, fun _ hm _ he heq => ?_⟩
    obtain ⟨m, hm_m, rfl⟩ := List.mem_map.mp hm
    obtain ⟨e, he_m, h2⟩ := List.mem_map.mp he
    exact hmuts_shrs_disj m hm_m e he_m (heq.trans h2.symm)
  have hL_old : ∀ ℓ, Ω_n.containsLoan ℓ →
      overrideLoanMapN L (muts.map (fun m => (m.ℓ_out, m.ℓ_pl)) ++ shrs.map (fun e => (e.ℓ_out, e.ℓ_pl))) ℓ = L ℓ :=
    fun ℓ hc => overrideLoanMapN_not_mem fun hm => by
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hm
      rcases List.mem_append.mp hp with hp_m | hp_e
      · obtain ⟨m, hm_m, rfl⟩ := List.mem_map.mp hp_m; exact (hm_info m hm_m).2 hc
      · obtain ⟨e, he_m, rfl⟩ := List.mem_map.mp hp_e; exact (he_info e he_m).2 hc
  have hS_old : ∀ ℓ, Ω_n.containsLoan ℓ → overrideShrCtxN S shrs ℓ = S ℓ := fun ℓ hc =>
    overrideShrCtxN_not_mem fun hm => by
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hm; exact (he_info e he).2 hc
  have hS_not : ∀ ℓ, ℓ ∉ shrs.map RetShrLeafN.ℓ_out → overrideShrCtxN S shrs ℓ = S ℓ := fun ℓ hnot =>
    overrideShrCtxN_not_mem hnot
  have hL_muts : ∀ m ∈ muts,
      overrideLoanMapN L (muts.map (fun m => (m.ℓ_out, m.ℓ_pl)) ++ shrs.map (fun e => (e.ℓ_out, e.ℓ_pl))) m.ℓ_out = m.ℓ_pl :=
    fun m hm => overrideLoanMapN_mem hL'_pairs_nd (List.mem_append_left _ (List.mem_map.mpr ⟨m, hm, rfl⟩))
  have hL_shrs : ∀ e ∈ shrs,
      overrideLoanMapN L (muts.map (fun m => (m.ℓ_out, m.ℓ_pl)) ++ shrs.map (fun e => (e.ℓ_out, e.ℓ_pl))) e.ℓ_out = e.ℓ_pl :=
    fun e he => overrideLoanMapN_mem hL'_pairs_nd (List.mem_append_right _ (List.mem_map.mpr ⟨e, he, rfl⟩))
  have hS_shrs : ∀ e ∈ shrs, overrideShrCtxN S shrs e.ℓ_out = some (e.u_pl, e.hv) := fun e he =>
    overrideShrCtxN_mem hb.shrs_out_nodup he
  have hS_sym_not : ∀ σ, σ ∉ symBs.map RetSymBLeafN.σ → overrideSymCtxN S_sym symBs σ = S_sym σ := fun σ hnot =>
    overrideSymCtxN_not_mem hnot
  have hS_sym_sb : ∀ b ∈ symBs, overrideSymCtxN S_sym symBs b.σ = some b.real := fun b hb_m =>
    overrideSymCtxN_mem hb.symBs_nodup hb_m
  have hS_sym_old : ∀ σ r_old, S_sym_in σ = some r_old →
      overrideSymCtxN S_sym symBs σ = some r_old := by
    intro σ r_old hσ
    by_cases hfr : Ω_n.FreshSym σ
    · rw [(hS_sym_in σ).1 hfr] at hσ; cases hσ
    · rw [(hS_sym_in σ).2 hfr] at hσ
      rw [hS_sym_not σ fun hm => by
        obtain ⟨b, hb_m, rfl⟩ := List.mem_map.mp hm; exact hfr (hsymBs_fresh b hb_m)]
      exact hσ
  have harg_not_out_loan : ∀ ℓ, (∃ v ∈ argVals, v.containsLoan ℓ = Bool.true) →
      overrideLoanMapN L (muts.map (fun m => (m.ℓ_out, m.ℓ_pl)) ++ shrs.map (fun e => (e.ℓ_out, e.ℓ_pl))) ℓ = L ℓ :=
    fun ℓ ⟨v, hv, hvc⟩ => by
    refine overrideLoanMapN_not_mem fun hm => ?_
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hm
    have hvo : v_out.containsLoan p.1 = Bool.true ∨ AbsMap.containsLoan A_out p.1 := by
      rcases List.mem_append.mp hp with hp_m | hp_e
      · obtain ⟨m, hm_m, rfl⟩ := List.mem_map.mp hp_m
        exact .inr ⟨m.ρ, .inl ⟨.loanMut m.ℓ_out m.τ,
          (hb.out_mem m.ρ (.loanMut m.ℓ_out m.τ)).mpr (.inr ⟨m, hm_m, rfl, rfl⟩),
          by simp [Val.containsLoan]⟩⟩
      · obtain ⟨e, he_m, rfl⟩ := List.mem_map.mp hp_e
        exact .inr ⟨e.ρ, .inl ⟨.loanShr e.ℓ_out e.v_in,
          (hb.out_mem e.ρ (.loanShr e.ℓ_out e.v_in)).mpr (.inl ⟨e, he_m, rfl, rfl⟩),
          by simp [Val.containsLoan]⟩⟩
    exact absurd hvc (by simp [hno_loan_share v hv p.1 hvo])
  have hbor_dir_nest_in_arg : ∀ {r : RegionVar} {ℓ : Loan},
      r ∈ fd.regions →
      ((∃ p ∈ (A_in_dir r).flatMap activeBorrowMutTys, p.1 = ℓ) ∨
       (∃ p ∈ P_in r, ∃ τ R, p = .pendingProjLoans ℓ τ R)) →
      1 ≤ (argVals.map (Val.countBorrowMut ℓ)).sum := fun hr h =>
    projInputsNested_bor_dir_or_pipe_sum_pos (hpin_nested _ hr) h
  have harg_sum_containsLoan : ∀ {ℓ : Loan}, 1 ≤ (argVals.map (Val.countBorrowMut ℓ)).sum →
      ∃ v ∈ argVals, v.containsLoan ℓ = Bool.true := fun {ℓ} hsum => by
    obtain ⟨v, hv, hvc⟩ := list_sum_countBorrowMut_pos hsum
    exact ⟨v, hv, Val.containsLoan_of_containsBorrowMut (Val.containsBorrowMut_iff_countBorrowMut_pos.mpr hvc)⟩
  have hL_in_dir : ∀ r ∈ fd.regions, ∀ p ∈ (A_in_dir r).flatMap activeBorrowMutTys,
      overrideLoanMapN L (muts.map (fun m => (m.ℓ_out, m.ℓ_pl)) ++ shrs.map (fun e => (e.ℓ_out, e.ℓ_pl))) p.1 = L p.1 :=
    fun r hr p hp => harg_not_out_loan p.1
      (harg_sum_containsLoan (hbor_dir_nest_in_arg hr (.inl ⟨p, hp, rfl⟩)))
  have hL_in_nest : ∀ r ∈ fd.regions, ∀ p ∈ (A_in_nest r).flatMap activeBorrowMutTys,
      overrideLoanMapN L (muts.map (fun m => (m.ℓ_out, m.ℓ_pl)) ++ shrs.map (fun e => (e.ℓ_out, e.ℓ_pl))) p.1 = L p.1 :=
    fun r hr p hp => by
      obtain ⟨w, hw, hwm⟩ := List.mem_flatMap.mp hp
      have hc : 1 ≤ w.countBorrowMut p.1 := activeBorrowMutTys_countBorrowMut_pos_mk hwm
      have hin_arg : 1 ≤ (argVals.map (Val.countBorrowMut p.1)).sum :=
        projInputsNested_vals_countBorrowMut_pos_mk (hpin_nested r hr) ⟨w, List.mem_append_right _ hw, hc⟩
      exact harg_not_out_loan p.1 (harg_sum_containsLoan hin_arg)
  have hL_pipe_in : ∀ r ∈ nestedInner, ∀ p ∈ P_in r, ∀ ℓ τ, p = .pendingProjLoans ℓ τ [r] →
      overrideLoanMapN L (muts.map (fun m => (m.ℓ_out, m.ℓ_pl)) ++ shrs.map (fun e => (e.ℓ_out, e.ℓ_pl))) ℓ = L ℓ :=
    fun r hr p hp ℓ τ hpeq => harg_not_out_loan ℓ
      (harg_sum_containsLoan (hbor_dir_nest_in_arg (hsub_ni r hr) (.inr ⟨p, hp, τ, [r], hpeq⟩)))
  have hL_inShrs : ∀ x ∈ inShrs,
      overrideLoanMapN L (muts.map (fun m => (m.ℓ_out, m.ℓ_pl)) ++ shrs.map (fun e => (e.ℓ_out, e.ℓ_pl))) x.2.1 = L x.2.1 :=
    fun x hx => overrideLoanMapN_not_mem fun hm => by
      obtain ⟨p, hm', hp⟩ := List.mem_map.mp hm
      have hcx : Ω_n.containsLoan p.1 := hp ▸ State.containsLoan_of_containsLoanShr (hin_shr_info x hx).2.1
      rcases List.mem_append.mp hm' with hm_m | hm_e
      · obtain ⟨m, hm_m', rfl⟩ := List.mem_map.mp hm_m; exact (hm_info m hm_m').2 hcx
      · obtain ⟨e, he_m, rfl⟩ := List.mem_map.mp hm_e; exact (he_info e he_m).2 hcx
  have hS_in : ∀ x ∈ inShrs, ∃ hv, overrideShrCtxN S shrs x.2.1 = some (x.2.2.2, hv) := fun x hx => by
    obtain ⟨_, hcx, hv_s, hSx⟩ := hin_shr_info x hx
    refine ⟨hv_s, ?_⟩
    rw [hS_old x.2.1 (State.containsLoan_of_containsLoanShr hcx), hSx]
  have hno_pl_in : ∀ r ∈ fd.regions, ∀ p ∈ (A_in r).2, p.isProjLoans = Bool.false ∧ p.isPending = Bool.false :=
    fun r hr => (projInputsNested_vals_projs_wf (hpin_nested r hr)).2
  have hS_sym_in_projs : ∀ r ∈ fd.regions, ∀ p ∈ (A_in r).2, S_sym_in p.symId = S_sym p.symId := by
    intro r hr p hp
    have hinP : p ∈ fd.regions.flatMap fun ρ => (A_in ρ).2 := List.mem_flatMap.mpr ⟨r, hr, hp⟩
    have ⟨hnl, hnp⟩ := hno_pl_in r hr p hp
    have hnfr := instSig_inProjs_not_fresh_nl hpart_ok hinP hnl hnp
    exact (hS_sym_in p.symId).2 hnfr
  have hL_ext_not_l : ∀ ℓ ℓ_pl, L_ext ℓ = some ℓ_pl →
      overrideLoanMapN L (muts.map (fun m => (m.ℓ_out, m.ℓ_pl)) ++ shrs.map (fun e => (e.ℓ_out, e.ℓ_pl))) ℓ = L ℓ :=
    fun ℓ ℓ_pl hLe => overrideLoanMapN_not_mem fun hm => by
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hm
      rcases List.mem_append.mp hp with hp_m | hp_e
      · obtain ⟨m, hm_m, rfl⟩ := List.mem_map.mp hp_m
        exact hL_ext_not m.ℓ_out ℓ_pl hLe (List.mem_append_left _ (List.mem_map_of_mem hm_m))
      · obtain ⟨e, he_m, rfl⟩ := List.mem_map.mp hp_e
        exact hL_ext_not e.ℓ_out ℓ_pl hLe (List.mem_append_right _ (List.mem_map_of_mem he_m))
  have hL_ext_not_shrs : ∀ ℓ ℓ_pl, L_ext ℓ = some ℓ_pl → ℓ ∉ shrs.map RetShrLeafN.ℓ_out :=
    fun ℓ ℓ_pl hLe hm => hL_ext_not ℓ ℓ_pl hLe (List.mem_append_right _ hm)
  exact ⟨hL_old, hS_old, hS_not, hL_muts, hL_shrs, hS_shrs, hS_sym_not, hS_sym_sb, hS_sym_old,
    hL_in_dir, hL_in_nest, hL_pipe_in, hL_inShrs, hS_in, hS_sym_in_projs, hL_ext_not_l, hL_ext_not_shrs⟩

omit [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem mkCallNested_pure1_sym_fin
    {L_ext : Loan → Option LLBC.Loan} {S_sym_ext S_sym : SymCtx}
    {Ω₀ Ω_n Ω_abs Ω' : State} {dest : Place} {h : Hole} {u : Unnamed}
    {fd : FunDecl} {args : List Operand} {argVals : List Val}
    {As : List RegionAbs} {v_out v_p : Val} {v_ret_llbc : LLBC.Val} {hv_ret : DataVal}
    {shrRets : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val)}
    {absIds pipeIds : List AbsId}
    {A_in A_out : RegionVar → List Val × List AbsProj}
    {A_in_dir A_in_nest : RegionVar → List Val}
    {P_in P_out : RegionVar → List AbsProj}
    {pipeChildTys : RegionVar → List DataTy}
    {outerEdgeTys : RegionVar → RegionVar → List DataTy}
    {noPureShr : Bool} {staticId : AbsId}
    {muts : List RetMutLeafN} {shrs : List RetShrLeafN}
    {syms : List RetSymLeafN} {symBs : List RetSymBLeafN}
    {S_sym_in S_sym' : SymCtx}
    (hpin₀ : ExtSymCtxPin S_sym_ext S_sym Ω₀)
    (hΩ₀ : PartialStateWF Ω₀)
    (hnsum : (fd.params.map Prod.snd).all Ty.noNestedMutInSum = Bool.true)
    (hargs : EvalArgs .llbcSharp Ω₀ args argVals Ω_n)
    (hinst : InstSig Ω_n fd.regions (fd.params.map Prod.snd) argVals fd.retTy As v_out)
    (habs : Ω_abs = Ω_n.pushAbsList As)
    (hres : ResolvePlace Ω_abs .mut dest h) (hlook : Ω_abs.lookup h = some v_p)
    (hupd : Ω_abs.update h v_out = some Ω')
    (hΩ_fin_ua : (Ω'.set (.unnamed u) v_p).AllUniqueAbs)
    (hpin_nested : ∀ r ∈ fd.regions, ProjInputsNested Ω_n r argVals (fd.params.map Prod.snd)
      (A_in_dir r) (A_in_nest r) (A_in r).2 (P_in r))
    (hA_in_vals : ∀ r ∈ fd.regions, (A_in r).1 = A_in_dir r ++ A_in_nest r)
    (hAs_eq : As = buildNestedAbsList fd.regions
      (nestedInnerRegionsOf fd.regions (fd.params.map Prod.snd) fd.retTy)
      absIds pipeIds (outerRegionsOfInnerTys (fd.params.map Prod.snd) fd.retTy)
      (fun _ => []) (fun r => P_in r ++ P_out r)
      (fun r => (A_in r).1 ++ (A_out r).1) (fun r => (A_in r).2 ++ (A_out r).2)
      pipeChildTys outerEdgeTys noPureShr ++ mkStaticOutAbs staticId (A_out staticRegion).1)
    (hAs_shape : ∀ A ∈ As, A.vals = [] ∨ (∃ r, A.vals = (A_out r).1) ∨ ∃ r ∈ fd.regions, A.vals = (A_in r).1 ++ (A_out r).1)
    (hb : RetOutBundleNested fd.retTy v_out A_out P_out v_ret_llbc hv_ret shrRets muts shrs syms symBs)
    (hsymBs_fresh : ∀ b ∈ symBs, Ω_n.FreshSym b.σ)
    (hL_ext_not : ∀ ℓ ℓ_pl, L_ext ℓ = some ℓ_pl → ℓ ∉ muts.map RetMutLeafN.ℓ_out ++ shrs.map RetShrLeafN.ℓ_out)
    (hS_sym_not : ∀ σ, σ ∉ symBs.map RetSymBLeafN.σ → S_sym' σ = S_sym σ)
    (hS_sym_sb : ∀ b ∈ symBs, S_sym' b.σ = some b.real)
    (hS_sym_old : ∀ σ r_old, S_sym_in σ = some r_old → S_sym' σ = some r_old)
    (hS_sym_in_projs : ∀ r ∈ fd.regions, ∀ p ∈ (A_in r).2, S_sym_in p.symId = S_sym p.symId)
    (hin_projs_spine : ∀ r ps_dir ps_nest projs_in pipe_in,
      ProjInputsNested Ω_n r argVals (fd.params.map Prod.snd)
        ps_dir ps_nest projs_in pipe_in →
      ∀ p ∈ projs_in, p.isPending = Bool.false →
        ∃ sr, S_sym p.symId = some sr ∧ (p.ty.hasShrBorrows = Bool.false → ShrSpineOK p.ty sr.lv = Bool.true))
    (h_arg_slots : ∀ r ∈ fd.regions, ∀ ps_dir ps_nest projs_in pipe_in,
      ProjInputsNested Ω_n r argVals (fd.params.map Prod.snd)
        ps_dir ps_nest projs_in pipe_in →
      (∀ p ∈ pipe_in, ∃ ℓ τ_in, p = .pendingProjLoans ℓ τ_in [r])) :
    (∀ ℓ ℓ_pl, L_ext ℓ = some ℓ_pl → ∀ A ∈ As, A.containsLoanMut ℓ = Bool.false) ∧
    (∀ A ∈ As, ∀ p ∈ A.projs, p.isPending = Bool.false →
      ∃ sr, S_sym' p.symId = some sr ∧ (p.ty.hasShrBorrows = Bool.false → ShrSpineOK p.ty sr.lv = Bool.true)) ∧
    ExtSymCtxPin S_sym_ext S_sym' (Ω'.set (.unnamed u) v_p) := by
  have he_vin_props := mkCallNested_shr_vin_props hb
  have hL_ext_not_As : ∀ ℓ ℓ_pl, L_ext ℓ = some ℓ_pl → ∀ A ∈ As, A.containsLoanMut ℓ = Bool.false := by
    intro ℓ ℓ_pl hLe A hA
    have hout_lm : ∀ {r : RegionVar} {w : Val}, w ∈ (A_out r).1 → w.containsLoanMut ℓ = Bool.false := by
      intro r w hw
      rcases (hb.out_mem r w).mp hw with ⟨e, he, _, rfl⟩ | ⟨m, hm, _, rfl⟩
      · simp [Val.containsLoanMut, (he_vin_props e he).2.1 ℓ]
      · have hne : ℓ ≠ m.ℓ_out := fun heq =>
          hL_ext_not ℓ ℓ_pl hLe (heq ▸ List.mem_append_left _ (List.mem_map_of_mem hm))
        simp [Val.containsLoanMut, hne]
    rcases hAs_shape A hA with hnil | ⟨r, hvals⟩ | ⟨r, hr, hvals⟩
    · simp [RegionAbs.containsLoanMut, hnil]
    · simp only [RegionAbs.containsLoanMut, hvals, List.any_eq_false]
      intro w hw; simp [hout_lm hw]
    · simp only [RegionAbs.containsLoanMut, hvals, List.any_append, Bool.or_eq_false_iff, List.any_eq_false]
      refine ⟨fun w hw => ?_, fun w hw => by simp [hout_lm hw]⟩
      exact Bool.eq_false_iff.mp ((projInputsNested_vals_clean (hpin_nested r hr)).1 w
        (hA_in_vals r hr ▸ hw) |>.2.2.2 ℓ)
  have hAs_projs_some : ∀ A ∈ As, ∀ p ∈ A.projs, p.isPending = Bool.false →
      ∃ sr, S_sym' p.symId = some sr ∧ (p.ty.hasShrBorrows = Bool.false → ShrSpineOK p.ty sr.lv = Bool.true) := by
    intro A hA p hp hnp
    rw [hAs_eq] at hA
    rcases List.mem_append.mp hA with hA_fin | hA_st
    · dsimp only [buildNestedAbsList] at hA_fin
      obtain ⟨r, hr, hAr⟩ := List.mem_flatMap.mp hA_fin
      have handle_main : ∀ q ∈ (A_in r).2 ++ (A_out r).2, q.isPending = Bool.false →
          ∃ sr, S_sym' q.symId = some sr ∧ (q.ty.hasShrBorrows = Bool.false → ShrSpineOK q.ty sr.lv = Bool.true) :=
        fun q hq hnq => by
        rcases List.mem_append.mp hq with hq_in | hq_out
        · obtain ⟨sr, hsr, hsp⟩ := hin_projs_spine r _ _ _ _ (hpin_nested r hr) q hq_in hnq
          exact ⟨sr, hS_sym_old q.symId sr ((hS_sym_in_projs r hr q hq_in).trans hsr), hsp⟩
        · obtain ⟨b, hb_m, hbo, _, rfl⟩ := (hb.out_projs_mem r q).mp hq_out
          refine ⟨b.real, hS_sym_sb b hb_m, fun hno => ?_⟩
          have hwf := b.real_wf
          cases hr_b : b.real with
          | owned lv shrOrig =>
            rw [hr_b] at hwf
            exact ShrSpineOK_of_SymTyMatchesOwn hwf.1 hno
          | shared u_pl shrOrig =>
            rw [hr_b] at hwf
            exact False.elim (by rw [hwf.2.2.2.2.2] at hbo; cases hbo)
      have handle_pipe : ∀ q ∈ P_in r ++ P_out r, q.isPending = Bool.false → False := fun q hq hnq => by
        rcases List.mem_append.mp hq with hq_in | hq_out
        · obtain ⟨_, _, rfl⟩ := h_arg_slots r hr _ _ _ _ (hpin_nested r hr) q hq_in
          cases hnq
        · obtain ⟨m, _, rfl⟩ := List.mem_map.mp (hb.pipe_eq r ▸ hq_out)
          cases hnq
      split at hAr
      · rcases List.mem_cons.mp hAr with rfl | hAr'
        · exact False.elim (handle_pipe p hp hnp)
        · rcases List.mem_cons.mp hAr' with rfl | hnil
          · exact handle_main p hp hnp
          · cases hnil
      · rcases List.mem_cons.mp hAr with rfl | hnil
        · exact handle_main p hp hnp
        · cases hnil
    · obtain ⟨_, rfl⟩ := mem_mkStaticOutAbs hA_st
      cases hp
  have hpin' : ExtSymCtxPin S_sym_ext S_sym' (Ω'.set (.unnamed u) v_p) :=
    extSymCtxPin_of_callSymbolic_nl hΩ₀ hargs hinst (fun _ => hnsum)
      habs hres hlook hupd hΩ_fin_ua hpin₀ fun σ hnf =>
        hS_sym_not σ fun hm => by
          obtain ⟨b, hb_m, rfl⟩ := List.mem_map.mp hm; exact hnf (hsymBs_fresh b hb_m)
  exact ⟨hL_ext_not_As, hAs_projs_some, hpin'⟩

omit [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem mkCallNested_pure2_ctx_wf
    {ctx : NestedResCtx GF} {CtxWF : NestedResCtx GF → Prop}
    {resBor : LLBC.Loan → LLBC.Val → ShrList → IProp GF}
    {resLoan : LLBC.Loan → LLBC.Val → ShrList → DataVal → IProp GF}
    {remAbs : RegionVar → List DataVal → IProp GF}
    {remAbsShr : RegionVar → IProp GF}
    {outerChildEdgeShr : RegionVar → RegionVar → IProp GF}
    {L' : Loan → LLBC.Loan} {fd : FunDecl} {absIds pipeIds : List AbsId}
    {inBorLoans : List Loan} {muts : List RetMutLeafN}
    {childSlotPairs : List (Loan × SlotKey)} {staticId : AbsId}
    (hCtx_pres : ∀ (ctx : NestedResCtx GF) resBor' resLoan' consumers' edgeChildTys'
        remAbs' remAbsShr' loanChildSlot',
      CtxWF ctx →
      (∀ ℓ, (∀ v shr, resBor' ℓ v shr ⊢ resBor' ℓ v shr ∗ resBor' ℓ v shr) ∨ resBor' ℓ = ctx.resBor ℓ) →
      (∀ ℓ, (∀ v shr hv₁ hv₂, resLoan' ℓ v shr hv₁ ⊢ resLoan' ℓ v shr hv₂) ∨ resLoan' ℓ = ctx.resLoan ℓ) →
      (∀ ℓ, (∀ v shr hv, resLoan' ℓ v shr hv ⊢ resLoan' ℓ v shr hv ∗ resLoan' ℓ v shr hv) ∨ resLoan' ℓ = ctx.resLoan ℓ) →
      (∀ ℓ k, loanChildSlot' ℓ = some k →
        (∃ p c i, k = LLBCSharp.SlotKey.childOut p c i) ∨ ctx.loanChildSlot? ℓ = some k) →
      CtxWF ⟨resBor', resLoan', consumers', edgeChildTys', remAbs', remAbsShr', loanChildSlot'⟩)
    (hCtxWF : CtxWF ctx)
    (hresLoan_indep : ∀ ℓ v shr hv₁ hv₂, resLoan ℓ v shr hv₁ ⊢ resLoan ℓ v shr hv₂)
    (hresBor_dup : ∀ ℓ v shr, resBor ℓ v shr ⊢ resBor ℓ v shr ∗ resBor ℓ v shr)
    (hresLoan_dup : ∀ ℓ v shr hv, resLoan ℓ v shr hv ⊢ resLoan ℓ v shr hv ∗ resLoan ℓ v shr hv)
    (hchildSlotPairs_eq : childSlotPairs =
      (nestedInnerRegionsOf fd.regions (fd.params.map Prod.snd) fd.retTy).flatMap fun r =>
        (muts.filter (fun m => isNestedMutSlot m.τ && m.τ.containsRegion r)).mapIdx fun idx m =>
          (m.ℓ_out, SlotKey.childOut
            ((lookupRegionAbsId? (absIds.zip fd.regions) m.ρ).getD 0)
            ((lookupRegionAbsId? (pipeIds.zip
              (nestedInnerRegionsOf fd.regions (fd.params.map Prod.snd) fd.retTy)) r).getD 0) idx)) :
    CtxWF (clearStaticIdCtx staticId (callNestedCtxExt ctx resBor resLoan remAbs remAbsShr outerChildEdgeShr
      L' fd absIds pipeIds inBorLoans childSlotPairs muts)) := by
  let ctx' := clearStaticIdCtx staticId (callNestedCtxExt ctx resBor resLoan remAbs remAbsShr outerChildEdgeShr
    L' fd absIds pipeIds inBorLoans childSlotPairs muts)
  change CtxWF ctx'
  refine hCtx_pres ctx ctx'.resBor ctx'.resLoan ctx'.consumers ctx'.edgeChildTys
    ctx'.remAbs ctx'.remAbsShr ctx'.loanChildSlot? hCtxWF ?_ ?_ ?_ ?_
  · intro ℓ
    dsimp only [ctx', clearStaticIdCtx, callNestedCtxExt]
    split
    · left; intro v shr; exact hresBor_dup (L' ℓ) v shr
    · right; rfl
  · intro ℓ
    dsimp only [ctx', clearStaticIdCtx, callNestedCtxExt]
    cases hmut : muts.find? (fun m => m.ℓ_out == ℓ) with
    | none => right; rfl
    | some m => left; intro v shr hv₁ hv₂; exact hresLoan_indep m.ℓ_pl v shr hv₁ hv₂
  · intro ℓ
    dsimp only [ctx', clearStaticIdCtx, callNestedCtxExt]
    cases hmut : muts.find? (fun m => m.ℓ_out == ℓ) with
    | none => right; rfl
    | some m => left; intro v shr hv; exact hresLoan_dup m.ℓ_pl v shr hv
  · intro ℓ k hk
    dsimp only [ctx', clearStaticIdCtx, callNestedCtxExt] at hk
    cases hf : childSlotPairs.find? (fun p => p.1 == ℓ) with
    | none => rw [hf] at hk; exact .inr hk
    | some p =>
      rw [hf] at hk; cases hk
      have hp_mem := List.mem_of_find?_eq_some hf
      rw [hchildSlotPairs_eq] at hp_mem
      obtain ⟨r, _, hp_r⟩ := List.mem_flatMap.mp hp_mem
      obtain ⟨idx, _, rfl⟩ := List.mem_mapIdx.mp hp_r
      exact .inl ⟨_, _, idx, rfl⟩

omit [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem mkCallNested_pure2_fracs
    {fracsAbsReq fracsAbsOut : AbsId → FracMap}
    {Ω_n : State} {fd : FunDecl} {As : List RegionAbs}
    {inShrs : List (RegionVar × Loan × PosFrac × LLBC.Val)} {shrs : List RetShrLeafN}
    {absIds pipeIds : List AbsId}
    {A_in A_out : RegionVar → List Val × List AbsProj}
    {P_in P_out : RegionVar → List AbsProj}
    {pipeChildTys : RegionVar → List DataTy}
    {outerEdgeTys : RegionVar → RegionVar → List DataTy}
    {noPureShr : Bool} {staticId : AbsId}
    {reqPairs outPairs : List (AbsId × FracMap)}
    {fracsReq' fracsOut' : AbsId → FracMap}
    (hreqPairs_eq : reqPairs =
      (staticId, FracMap.empty) :: ((absIds.zip fd.regions).map (fun (aid, r) =>
        (aid, shrFoldNested ((shrs.filter fun e => e.ρ == r).map fun e => (e.ρ, e.ℓ_out, e.q, e.u_pl)))) ++
      pipeIds.map (fun aid => (aid, FracMap.empty))))
    (houtPairs_eq : outPairs =
      (staticId, FracMap.empty) :: ((absIds.zip fd.regions).map (fun (aid, r) =>
        (aid, shrFoldNested (inShrs.filter fun x => x.1 == r))) ++
      pipeIds.map (fun aid => (aid, FracMap.empty))))
    (hfracsReq_eq : fracsReq' = overrideAbsFracN fracsAbsReq reqPairs)
    (hfracsOut_eq : fracsOut' = overrideAbsFracN fracsAbsOut outPairs)
    (hndR : fd.regions.Nodup)
    (hin_shr_reg : ∀ x ∈ inShrs, x.1 ∈ fd.regions)
    (hndNI : (nestedInnerRegionsOf fd.regions (fd.params.map Prod.snd) fd.retTy).Nodup)
    (hlenA : absIds.length = fd.regions.length)
    (hlenP : pipeIds.length = (nestedInnerRegionsOf fd.regions (fd.params.map Prod.snd) fd.retTy).length)
    (hnd_ids : (absIds ++ pipeIds).Nodup)
    (hstaticDisj : staticId ∉ absIds ++ pipeIds)
    (hfresh_ids : ∀ aid ∈ absIds ++ pipeIds, Ω_n.FreshAbsId aid)
    (hstaticFresh : Ω_n.FreshAbsId staticId)
    (hAs_eq : As = buildNestedAbsList fd.regions
      (nestedInnerRegionsOf fd.regions (fd.params.map Prod.snd) fd.retTy)
      absIds pipeIds (outerRegionsOfInnerTys (fd.params.map Prod.snd) fd.retTy)
      (fun _ => []) (fun r => P_in r ++ P_out r)
      (fun r => (A_in r).1 ++ (A_out r).1) (fun r => (A_in r).2 ++ (A_out r).2)
      pipeChildTys outerEdgeTys noPureShr ++ mkStaticOutAbs staticId (A_out staticRegion).1) :
    fracsReq' staticId = FracMap.empty ∧
    fracsOut' staticId = FracMap.empty ∧
    (∀ r ∈ fd.regions, fracsReq' ((lookupRegionAbsId? (absIds.zip fd.regions) r).getD 0) =
      shrFoldNested ((shrs.filter fun e => e.ρ == r).map fun e => (e.ρ, e.ℓ_out, e.q, e.u_pl))) ∧
    (∀ r ∈ fd.regions, fracsOut' ((lookupRegionAbsId? (absIds.zip fd.regions) r).getD 0) =
      shrFoldNested (inShrs.filter fun x => x.1 == r)) ∧
    (∀ r ∈ nestedInnerRegionsOf fd.regions (fd.params.map Prod.snd) fd.retTy,
      fracsReq' ((lookupRegionAbsId? (pipeIds.zip
        (nestedInnerRegionsOf fd.regions (fd.params.map Prod.snd) fd.retTy)) r).getD 0) = FracMap.empty) ∧
    (∀ r ∈ nestedInnerRegionsOf fd.regions (fd.params.map Prod.snd) fd.retTy,
      fracsOut' ((lookupRegionAbsId? (pipeIds.zip
        (nestedInnerRegionsOf fd.regions (fd.params.map Prod.snd) fd.retTy)) r).getD 0) = FracMap.empty) ∧
    (∀ B ∈ Ω_n.abs, fracsReq' B.absId = fracsAbsReq B.absId) ∧
    (∀ B ∈ Ω_n.abs, fracsOut' B.absId = fracsAbsOut B.absId) ∧
    (∀ A ∈ As, ∀ ℓ, optQpLe (fracsReq' A.absId ℓ)
      (shrFoldNested (shrs.map fun e => (e.ρ, e.ℓ_out, e.q, e.u_pl)) ℓ)) ∧
    foldAbsFrac As fracsOut' = shrFoldNested inShrs := by
  let nestedInner := nestedInnerRegionsOf fd.regions (fd.params.map Prod.snd) fd.retTy
  have hnd_st_ids : (staticId :: (absIds ++ pipeIds)).Nodup := List.nodup_cons.mpr ⟨hstaticDisj, hnd_ids⟩
  have hreq_fst : reqPairs.map Prod.fst = staticId :: (absIds ++ pipeIds) := by
    rw [hreqPairs_eq]
    simp only [List.map_cons, List.map_append, List.map_map]
    congr 1; congr 1
    · have : (Prod.fst ∘ fun p : AbsId × RegionVar =>
          (p.1, shrFoldNested ((shrs.filter fun e => e.ρ == p.2).map
            fun e => (e.ρ, e.ℓ_out, e.q, e.u_pl)))) = Prod.fst := rfl
      rw [this, List.map_fst_zip (Nat.le_of_eq hlenA)]
    · have : (Prod.fst ∘ fun aid : AbsId => (aid, FracMap.empty)) = id := rfl
      rw [this, List.map_id]
  have hout_fst : outPairs.map Prod.fst = staticId :: (absIds ++ pipeIds) := by
    rw [houtPairs_eq]
    simp only [List.map_cons, List.map_append, List.map_map]
    congr 1; congr 1
    · have : (Prod.fst ∘ fun p : AbsId × RegionVar =>
          (p.1, shrFoldNested (inShrs.filter fun x => x.1 == p.2))) = Prod.fst := rfl
      rw [this, List.map_fst_zip (Nat.le_of_eq hlenA)]
    · have : (Prod.fst ∘ fun aid : AbsId => (aid, FracMap.empty)) = id := rfl
      rw [this, List.map_id]
  have hreq_static : fracsReq' staticId = FracMap.empty := by
    rw [hfracsReq_eq]; exact overrideAbsFracN_mem (hreq_fst ▸ hnd_st_ids) (hreqPairs_eq ▸ List.mem_cons_self)
  have hout_static : fracsOut' staticId = FracMap.empty := by
    rw [hfracsOut_eq]; exact overrideAbsFracN_mem (hout_fst ▸ hnd_st_ids) (houtPairs_eq ▸ List.mem_cons_self)
  have hreq_main : ∀ r ∈ fd.regions, fracsReq' ((lookupRegionAbsId? (absIds.zip fd.regions) r).getD 0) =
      shrFoldNested ((shrs.filter fun e => e.ρ == r).map fun e => (e.ρ, e.ℓ_out, e.q, e.u_pl)) := by
    intro r hr
    obtain ⟨j, hj_r, rfl⟩ := List.mem_iff_getElem.mp hr
    let aid := absIds[j]'(hlenA ▸ hj_r)
    have haid : (aid, fd.regions[j]) ∈ absIds.zip fd.regions :=
      List.mem_iff_getElem.mpr ⟨j, by simp [List.length_zip, hlenA, hj_r], by simp [List.getElem_zip, aid]⟩
    have hzip_j := lookupRegionAbsId?_of_nodup_zip hndR hlenA j hj_r
    rw [hzip_j]; simp only [Option.getD_some]
    rw [hfracsReq_eq]
    exact overrideAbsFracN_mem (hreq_fst ▸ hnd_st_ids)
      (hreqPairs_eq ▸ List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_map.mpr ⟨(aid, fd.regions[j]), haid, rfl⟩)))
  have hout_main : ∀ r ∈ fd.regions, fracsOut' ((lookupRegionAbsId? (absIds.zip fd.regions) r).getD 0) =
      shrFoldNested (inShrs.filter fun x => x.1 == r) := by
    intro r hr
    obtain ⟨j, hj_r, rfl⟩ := List.mem_iff_getElem.mp hr
    let aid := absIds[j]'(hlenA ▸ hj_r)
    have haid : (aid, fd.regions[j]) ∈ absIds.zip fd.regions :=
      List.mem_iff_getElem.mpr ⟨j, by simp [List.length_zip, hlenA, hj_r], by simp [List.getElem_zip, aid]⟩
    have hzip_j := lookupRegionAbsId?_of_nodup_zip hndR hlenA j hj_r
    rw [hzip_j]; simp only [Option.getD_some]
    rw [hfracsOut_eq]
    exact overrideAbsFracN_mem (hout_fst ▸ hnd_st_ids)
      (houtPairs_eq ▸ List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_map.mpr ⟨(aid, fd.regions[j]), haid, rfl⟩)))
  have hreq_pipe : ∀ r ∈ nestedInner,
      fracsReq' ((lookupRegionAbsId? (pipeIds.zip nestedInner) r).getD 0) = FracMap.empty := by
    intro r hr
    obtain ⟨j, hj_r, rfl⟩ := List.mem_iff_getElem.mp hr
    let aid := pipeIds[j]'(hlenP ▸ hj_r)
    have hzip_j := lookupRegionAbsId?_of_nodup_zip hndNI hlenP j hj_r
    rw [hzip_j]; simp only [Option.getD_some]
    rw [hfracsReq_eq]
    exact overrideAbsFracN_mem (hreq_fst ▸ hnd_st_ids)
      (hreqPairs_eq ▸ List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_map.mpr ⟨aid, List.getElem_mem (hlenP ▸ hj_r), rfl⟩)))
  have hout_pipe : ∀ r ∈ nestedInner,
      fracsOut' ((lookupRegionAbsId? (pipeIds.zip nestedInner) r).getD 0) = FracMap.empty := by
    intro r hr
    obtain ⟨j, hj_r, rfl⟩ := List.mem_iff_getElem.mp hr
    let aid := pipeIds[j]'(hlenP ▸ hj_r)
    have hzip_j := lookupRegionAbsId?_of_nodup_zip hndNI hlenP j hj_r
    rw [hzip_j]; simp only [Option.getD_some]
    rw [hfracsOut_eq]
    exact overrideAbsFracN_mem (hout_fst ▸ hnd_st_ids)
      (houtPairs_eq ▸ List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_map.mpr ⟨aid, List.getElem_mem (hlenP ▸ hj_r), rfl⟩)))
  have hnot_st_ids : ∀ {B : RegionAbs}, B ∈ Ω_n.abs → B.absId ∉ staticId :: (absIds ++ pipeIds) := fun {B} hB hm => by
    rcases List.mem_cons.mp hm with heq | hmem
    · exact hstaticFresh ⟨B, hB, heq⟩
    · exact hfresh_ids B.absId hmem ⟨B, hB, rfl⟩
  have hreq_old : ∀ B ∈ Ω_n.abs, fracsReq' B.absId = fracsAbsReq B.absId := fun B hB =>
    hfracsReq_eq ▸ overrideAbsFracN_not_mem (hreq_fst ▸ hnot_st_ids hB)
  have hout_old : ∀ B ∈ Ω_n.abs, fracsOut' B.absId = fracsAbsOut B.absId := fun B hB =>
    hfracsOut_eq ▸ overrideAbsFracN_not_mem (hout_fst ▸ hnot_st_ids hB)
  have hreq_new : ∀ A ∈ As, ∀ ℓ, optQpLe (fracsReq' A.absId ℓ)
      (shrFoldNested (shrs.map fun e => (e.ρ, e.ℓ_out, e.q, e.u_pl)) ℓ) := fun A hA ℓ => by
    rw [hAs_eq] at hA
    rcases List.mem_append.mp hA with hA_fin | hA_st
    · dsimp only [buildNestedAbsList] at hA_fin
      obtain ⟨r, hr, hAr⟩ := List.mem_flatMap.mp hA_fin
      split at hAr
      · rename_i hc
        have hr_ni : r ∈ nestedInner := List.contains_iff_mem.mp hc
        rcases List.mem_cons.mp hAr with rfl | hAr'
        · dsimp only
          rw [hreq_pipe r hr_ni]
          dsimp only [FracMap.empty]; trivial
        · rcases List.mem_cons.mp hAr' with rfl | hnil
          · dsimp only
            rw [hreq_main r hr]
            simpa [List.map_map] using shrFoldNested_filter_le shrs (fun e => e.ρ == r) ℓ
          · cases hnil
      · rcases List.mem_cons.mp hAr with rfl | hnil
        · dsimp only
          rw [hreq_main r hr]
          simpa [List.map_map] using shrFoldNested_filter_le shrs (fun e => e.ρ == r) ℓ
        · cases hnil
    · obtain ⟨_, rfl⟩ := mem_mkStaticOutAbs hA_st
      dsimp only; rw [hreq_static]; exact optQpLe_none _
  have hfold_As : foldAbsFrac As fracsOut' = shrFoldNested inShrs := by
    let fR := fun r => shrFoldNested (inShrs.filter fun x => x.1 == r)
    have hadd_empty_right : ∀ f : FracMap, FracMap.add f FracMap.empty = f := fun f => by
      funext ℓ; cases hf : f ℓ <;> simp [FracMap.add, FracMap.empty, optQpAdd, hf]
    have hfoldr_foldl : ∀ (rs : List RegionVar) (acc : FracMap),
        rs.foldl (fun a r => FracMap.add a (fR r)) acc =
          FracMap.add acc (rs.foldr (fun r a => FracMap.add (fR r) a) FracMap.empty) := by
      intro rs
      induction rs with
      | nil => intro acc; exact (hadd_empty_right acc).symm
      | cons r rs ih =>
        intro acc
        simp only [List.foldl_cons, List.foldr_cons]
        rw [ih (FracMap.add acc (fR r)), FracMap.add_assoc]
    rw [hAs_eq, foldAbsFrac_append_mkStaticOutAbs_call _ staticId (A_out staticRegion).1 fracsOut' hout_static,
      foldAbsFrac_buildNestedAbsList (pipeChildTys := pipeChildTys)
        (outerEdgeTys := outerEdgeTys) (noPureShr := noPureShr) fracsOut' fR hout_main hout_pipe]
    have h := hfoldr_foldl fd.regions FracMap.empty
    rw [FracMap.empty_add] at h
    rw [← h]
    exact shrFoldNested_regions_sum hndR fun x hx => hin_shr_reg x hx
  exact ⟨hreq_static, hout_static, hreq_main, hout_main, hreq_pipe, hout_pipe, hreq_old, hout_old, hreq_new, hfold_As⟩

omit [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem mkCallNested_pure2_edges_waits
    {Ω₀ Ω_n : State} {fd : FunDecl} {As : List RegionAbs}
    {outerChildEdge : RegionVar → RegionVar → List DataVal → IProp GF}
    {absIds pipeIds : List AbsId}
    {A_in A_out : RegionVar → List Val × List AbsProj}
    {P_in P_out : RegionVar → List AbsProj}
    {pipeChildTys : RegionVar → List DataTy}
    {outerEdgeTys : RegionVar → RegionVar → List DataTy}
    {noPureShr : Bool} {staticId : AbsId}
    {newEdges : List (HandoffEdge GF)}
    (hwaits₀ : Ω₀.WaitsOnWF) (hΩ_n_abs_eq : Ω_n.abs = Ω₀.abs)
    (hndR : fd.regions.Nodup)
    (hsub_ni : ∀ r ∈ nestedInnerRegionsOf fd.regions (fd.params.map Prod.snd) fd.retTy, r ∈ fd.regions)
    (hndNI : (nestedInnerRegionsOf fd.regions (fd.params.map Prod.snd) fd.retTy).Nodup)
    (hlenA : absIds.length = fd.regions.length)
    (hlenP : pipeIds.length = (nestedInnerRegionsOf fd.regions (fd.params.map Prod.snd) fd.retTy).length)
    (hfresh_ids : ∀ aid ∈ absIds ++ pipeIds, Ω_n.FreshAbsId aid)
    (hAs_eq : As = buildNestedAbsList fd.regions
      (nestedInnerRegionsOf fd.regions (fd.params.map Prod.snd) fd.retTy)
      absIds pipeIds (outerRegionsOfInnerTys (fd.params.map Prod.snd) fd.retTy)
      (fun _ => []) (fun r => P_in r ++ P_out r)
      (fun r => (A_in r).1 ++ (A_out r).1) (fun r => (A_in r).2 ++ (A_out r).2)
      pipeChildTys outerEdgeTys noPureShr ++ mkStaticOutAbs staticId (A_out staticRegion).1)
    (hnewEdges_eq : newEdges =
      (fd.regions.filter (fun ρ' => !(nestedInnerRegionsOf fd.regions (fd.params.map Prod.snd) fd.retTy).contains ρ')).flatMap fun ρ' =>
        ((nestedInnerRegionsOf fd.regions (fd.params.map Prod.snd) fd.retTy).filter
          (fun ρ_in => (outerRegionsOfInnerTys (fd.params.map Prod.snd) fd.retTy ρ_in).contains ρ')).map fun ρ_in =>
          ⟨(lookupRegionAbsId? (absIds.zip fd.regions) ρ').getD 0,
            (lookupRegionAbsId? (pipeIds.zip
              (nestedInnerRegionsOf fd.regions (fd.params.map Prod.snd) fd.retTy)) ρ_in).getD 0,
            outerChildEdge ρ' ρ_in, iprop(emp)⟩) :
    HandoffEdgesWF (Ω_n.pushAbsList As) newEdges ∧
    (∀ e ∈ newEdges, e.prodId ∉ Ω_n.abs.map RegionAbs.absId ∧ e.consId ∉ Ω_n.abs.map RegionAbs.absId) ∧
    Ω_n.WaitsOnWF ∧
    (∀ A ∈ Ω_n.abs, ∀ C ∈ As, C.waitsOn.contains A.absId = Bool.false) := by
  let paramTys := fd.params.map Prod.snd
  let nestedInner := nestedInnerRegionsOf fd.regions paramTys fd.retTy
  let outerOf := outerRegionsOfInnerTys paramTys fd.retTy
  have hnf : HandoffEdgesWF (Ω_n.pushAbsList As) newEdges ∧
      ∀ e ∈ newEdges, e.prodId ∉ Ω_n.abs.map RegionAbs.absId ∧ e.consId ∉ Ω_n.abs.map RegionAbs.absId := by
    have hnf0 := newEdges_wf_and_fresh (Ω_n := Ω_n) (regions := fd.regions) (nestedInner := nestedInner)
      (absIds := absIds) (pipeIds := pipeIds) (outerOf := outerOf)
      (pipeVals := fun _ => []) (mainVals := fun r => (A_in r).1 ++ (A_out r).1)
      (pipeProjs := fun r => P_in r ++ P_out r) (mainProjs := fun r => (A_in r).2 ++ (A_out r).2)
      (pipeChildTys := pipeChildTys) (outerEdgeTys := outerEdgeTys) (noPureShr := noPureShr)
      outerChildEdge hndR hsub_ni hndNI hlenA hlenP hfresh_ids
    dsimp only [paramTys, nestedInner, outerOf] at hnf0
    rw [← hnewEdges_eq] at hnf0
    refine ⟨fun e he => ?_, hnf0.2⟩
    obtain ⟨⟨P, hP, hPid⟩, ⟨C, hC, hCid, hCw⟩⟩ := hnf0.1 e he
    have hsub_abs : ∀ {B : RegionAbs}, B ∈ (Ω_n.pushAbsList (buildNestedAbsList fd.regions nestedInner absIds pipeIds outerOf
        (fun _ => []) (fun r => P_in r ++ P_out r) (fun r => (A_in r).1 ++ (A_out r).1)
        (fun r => (A_in r).2 ++ (A_out r).2) pipeChildTys outerEdgeTys noPureShr)).abs →
        B ∈ (Ω_n.pushAbsList As).abs := fun hB => by
      dsimp only [State.pushAbsList] at hB ⊢
      rw [hAs_eq]
      rcases List.mem_append.mp hB with h1 | h2
      · exact List.mem_append_left _ h1
      · exact List.mem_append_right _ (List.mem_append_left _ h2)
    exact ⟨⟨P, hsub_abs hP, hPid⟩, ⟨C, hsub_abs hC, hCid, hCw⟩⟩
  have hΩ_waits : Ω_n.WaitsOnWF := ⟨fun C hC w hw => by
    obtain ⟨B, hB, rfl⟩ := hwaits₀.targets_exist C (hΩ_n_abs_eq ▸ hC) w hw
    exact ⟨B, hΩ_n_abs_eq ▸ hB, rfl⟩,
    fun C hC => hwaits₀.irrefl C (hΩ_n_abs_eq ▸ hC),
    fun C hC => hwaits₀.nodup C (hΩ_n_abs_eq ▸ hC),
    let ⟨rank, hrk⟩ := hwaits₀.acyclic; ⟨rank, fun C hC w hw => hrk C (hΩ_n_abs_eq ▸ hC) w hw⟩⟩
  have hlookup_mem_abs : ∀ ρ aid, lookupRegionAbsId? (absIds.zip fd.regions) ρ = some aid → aid ∈ absIds := by
    intro ρ aid hlk
    obtain ⟨p, hp, hpeq⟩ := List.exists_of_findSome?_eq_some hlk
    dsimp only at hpeq
    split at hpeq
    · cases hpeq; exact (List.of_mem_zip hp).1
    · cases hpeq
  have hAs_no_wait_old : ∀ A ∈ Ω_n.abs, ∀ C ∈ As, C.waitsOn.contains A.absId = Bool.false := by
    intro A hA C hC
    apply Bool.eq_false_iff.mpr
    intro hmem
    have hcid_mem : A.absId ∈ C.waitsOn := List.contains_iff_mem.mp hmem
    rw [hAs_eq] at hC
    rcases List.mem_append.mp hC with hC_fin | hC_st
    · have hcid_new : A.absId ∈ absIds ++ pipeIds := by
        dsimp only [buildNestedAbsList] at hC_fin
        obtain ⟨ρ, _, hCρ⟩ := List.mem_flatMap.mp hC_fin
        split at hCρ
        · rename_i hc
          have hρ_ni : ρ ∈ nestedInner := List.contains_iff_mem.mp hc
          rcases List.mem_cons.mp hCρ with rfl | hCρ'
          · obtain ⟨ρ', _, hlk⟩ := List.mem_filterMap.mp hcid_mem
            exact List.mem_append_left _ (hlookup_mem_abs ρ' _ hlk)
          · rcases List.mem_cons.mp hCρ' with rfl | hnil
            · simp only [List.mem_singleton] at hcid_mem
              obtain ⟨id_p, hid_p, hget_p, _⟩ := lookupRegionAbsId?_mem_getD hndNI hlenP hρ_ni
              rw [hcid_mem, hget_p]
              exact List.mem_append_right _ hid_p
            · cases hnil
        · rcases List.mem_cons.mp hCρ with rfl | hnil
          · cases hcid_mem
          · cases hnil
      exact hfresh_ids A.absId hcid_new ⟨A, hA, rfl⟩
    · obtain ⟨_, rfl⟩ := mem_mkStaticOutAbs hC_st; cases hcid_mem
  exact ⟨hnf.1, hnf.2, hΩ_waits, hAs_no_wait_old⟩

omit [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem mkCallNested_pure2_ctx_old
    {Ω₀ Ω_n : State} {args : List Operand} {argVals : List Val}
    {fd : FunDecl} {absIds pipeIds : List AbsId}
    {A_in : RegionVar → List Val × List AbsProj}
    {A_in_dir A_in_nest : RegionVar → List Val}
    {P_in : RegionVar → List AbsProj}
    {muts : List RetMutLeafN}
    {ctx : NestedResCtx GF}
    {resBor : LLBC.Loan → LLBC.Val → ShrList → IProp GF}
    {resLoan : LLBC.Loan → LLBC.Val → ShrList → DataVal → IProp GF}
    {remAbs : RegionVar → List DataVal → IProp GF}
    {remAbsShr : RegionVar → IProp GF}
    {outerChildEdgeShr : RegionVar → RegionVar → IProp GF}
    {L' : Loan → LLBC.Loan}
    {inBorLoans : List Loan} {childSlotPairs : List (Loan × SlotKey)}
    (hΩ₀ : PartialStateWF Ω₀) (hwaits₀ : Ω₀.WaitsOnWF) (hpend₀ : Ω₀.PendingProjWF)
    (hΩ_n_abs_eq : Ω_n.abs = Ω₀.abs)
    (hargs : EvalArgs .llbcSharp Ω₀ args argVals Ω_n)
    (hfresh_ids : ∀ id ∈ absIds ++ pipeIds, Ω_n.FreshAbsId id)
    (hm_info : ∀ m ∈ muts, m.ρ ∈ fd.retTy.allRegions ∧ Ω_n.FreshLoan m.ℓ_out)
    (hsub_ni : ∀ r ∈ nestedInnerRegionsOf fd.regions (fd.params.map Prod.snd) fd.retTy, r ∈ fd.regions)
    (hpin_nested : ∀ r ∈ fd.regions,
      ProjInputsNested Ω_n r argVals (fd.params.map Prod.snd)
        (A_in_dir r) (A_in_nest r) (A_in r).2 (P_in r))
    (hinBorLoans_eq : inBorLoans =
      fd.regions.flatMap (fun r =>
        ((A_in_dir r).flatMap activeBorrowMutTys).filterMap (fun p =>
          if isNestedMutSlot p.2 then some p.1 else none)) ++
      (nestedInnerRegionsOf fd.regions (fd.params.map Prod.snd) fd.retTy).flatMap (fun r =>
        (P_in r).filterMap fun p => match p with | .pendingProjLoans ℓ _ _ => some ℓ | _ => none))
    (hchildSlotPairs_eq : childSlotPairs =
      (nestedInnerRegionsOf fd.regions (fd.params.map Prod.snd) fd.retTy).flatMap fun r =>
        (muts.filter (fun m => isNestedMutSlot m.τ && m.τ.containsRegion r)).mapIdx fun idx m =>
          (m.ℓ_out, SlotKey.childOut ((lookupRegionAbsId? (absIds.zip fd.regions) m.ρ).getD 0)
            ((lookupRegionAbsId? (pipeIds.zip
              (nestedInnerRegionsOf fd.regions (fd.params.map Prod.snd) fd.retTy)) r).getD 0) idx)) :
    let ctx' := callNestedCtxExt ctx resBor resLoan remAbs remAbsShr outerChildEdgeShr
      L' fd absIds pipeIds inBorLoans childSlotPairs muts
    ∀ A ∈ Ω_n.abs,
      (∀ ℓ τ, (ℓ, τ) ∈ regionAbsBorrowMutTys A → isNestedMutSlot τ = Bool.true →
        ctx'.resBor ℓ = ctx.resBor ℓ) ∧
      (∀ ℓ τ R, .pendingProjLoans ℓ τ R ∈ A.projs → ctx'.resBor ℓ = ctx.resBor ℓ) ∧
      (∀ ℓ τ, (ℓ, τ) ∈ regionAbsLoanMutTys A → isNestedMutSlot τ = Bool.true →
        ctx'.resLoan ℓ = ctx.resLoan ℓ) ∧
      (∀ ℓ τ R, .pendingProjBorrows ℓ τ R ∈ A.projs →
        ctx'.resLoan ℓ = ctx.resLoan ℓ ∧ ctx'.loanChildSlot? ℓ = ctx.loanChildSlot? ℓ) ∧
      ctx'.consumers A.absId = ctx.consumers A.absId ∧
      (∀ cid, ctx'.edgeChildTys A.absId cid = ctx.edgeChildTys A.absId cid) ∧
      (∀ pid ∈ A.waitsOn, ctx'.edgeChildTys pid A.absId = ctx.edgeChildTys pid A.absId) ∧
      (∀ cid ∈ ctx.consumers A.absId, ∀ v, ctx'.remAbs A.absId cid v = ctx.remAbs A.absId cid v) ∧
      (∀ pid ∈ A.waitsOn, ∀ v, ctx'.remAbs pid A.absId v = ctx.remAbs pid A.absId v) ∧
      (∀ cid ∈ ctx.consumers A.absId, ctx'.remAbsShr A.absId cid = ctx.remAbsShr A.absId cid) ∧
      (∀ pid ∈ A.waitsOn, ctx'.remAbsShr pid A.absId = ctx.remAbsShr pid A.absId) :=
  mkNested_ctx_old (ctx := ctx) (resBor := resBor) (resLoan := resLoan)
    (remAbs := remAbs) (remAbsShr := remAbsShr) (outerChildEdgeShr := outerChildEdgeShr)
    (L' := L') (inBorLoans := inBorLoans) (childSlotPairs := childSlotPairs)
    (A_in_p := fun r => (A_in r).2)
    hΩ₀ hwaits₀ hpend₀ hΩ_n_abs_eq hargs hfresh_ids hm_info hsub_ni hpin_nested
    (fun ℓ hℓ => by
      rw [hinBorLoans_eq] at hℓ
      rcases List.mem_append.mp hℓ with h_dir | h_pipe
      · obtain ⟨r, hr, hp_r⟩ := List.mem_flatMap.mp h_dir
        obtain ⟨p, hp, hite⟩ := List.mem_filterMap.mp hp_r
        split at hite
        · cases hite; exact .inl ⟨r, hr, p, hp, rfl⟩
        · cases hite
      · obtain ⟨r, hr, hp_r⟩ := List.mem_flatMap.mp h_pipe
        obtain ⟨p, hp, hpm⟩ := List.mem_filterMap.mp hp_r
        cases p with
        | pendingProjLoans ℓ' τ_p R_p =>
          cases hpm; exact .inr ⟨r, hr, .pendingProjLoans ℓ τ_p R_p, hp, τ_p, R_p, rfl⟩
        | projLoans _ _ _ | projBorrows _ _ _ | pendingProjBorrows _ _ _ => cases hpm)
    (fun p hp => by
      rw [hchildSlotPairs_eq] at hp
      obtain ⟨r, _, hp_r⟩ := List.mem_flatMap.mp hp
      obtain ⟨idx, hi, rfl⟩ := List.mem_mapIdx.mp hp_r
      exact List.mem_map.mpr ⟨_, (List.mem_filter.mp (List.getElem_mem hi)).1, rfl⟩)

omit [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem mkCallNested_pure2_ctx_slots
    {ctx ctx' : NestedResCtx GF}
    {fd : FunDecl} {absIds pipeIds : List AbsId}
    {A_in_dir : RegionVar → List Val}
    {P_in : RegionVar → List AbsProj}
    {muts : List RetMutLeafN}
    {resBor : LLBC.Loan → LLBC.Val → ShrList → IProp GF}
    {resLoan : LLBC.Loan → LLBC.Val → ShrList → DataVal → IProp GF}
    {remAbs : RegionVar → List DataVal → IProp GF}
    {remAbsShr : RegionVar → IProp GF}
    {outerChildEdgeShr : RegionVar → RegionVar → IProp GF}
    {L' : Loan → LLBC.Loan}
    {inBorLoans : List Loan} {childSlotPairs : List (Loan × SlotKey)}
    (hndR : fd.regions.Nodup)
    (hsub_ni : ∀ r ∈ nestedInnerRegionsOf fd.regions (fd.params.map Prod.snd) fd.retTy, r ∈ fd.regions)
    (hndNI : (nestedInnerRegionsOf fd.regions (fd.params.map Prod.snd) fd.retTy).Nodup)
    (hlenA : absIds.length = fd.regions.length)
    (hlenP : pipeIds.length = (nestedInnerRegionsOf fd.regions (fd.params.map Prod.snd) fd.retTy).length)
    (hnd_ids : (absIds ++ pipeIds).Nodup)
    (hmuts_nd : (muts.map RetMutLeafN.ℓ_out).Nodup)
    (hnd_pairs : (childSlotPairs.map Prod.fst).Nodup)
    (hctx'_eq : ctx' = callNestedCtxExt ctx resBor resLoan remAbs remAbsShr outerChildEdgeShr
      L' fd absIds pipeIds inBorLoans childSlotPairs muts)
    (hinBorLoans_eq : inBorLoans =
      fd.regions.flatMap (fun r =>
        ((A_in_dir r).flatMap activeBorrowMutTys).filterMap (fun p =>
          if isNestedMutSlot p.2 then some p.1 else none)) ++
      (nestedInnerRegionsOf fd.regions (fd.params.map Prod.snd) fd.retTy).flatMap (fun r =>
        (P_in r).filterMap fun p => match p with | .pendingProjLoans ℓ _ _ => some ℓ | _ => none))
    (hchildSlotPairs_eq : childSlotPairs =
      (nestedInnerRegionsOf fd.regions (fd.params.map Prod.snd) fd.retTy).flatMap fun r =>
        (muts.filter (fun m => isNestedMutSlot m.τ && m.τ.containsRegion r)).mapIdx fun idx m =>
          (m.ℓ_out, SlotKey.childOut ((lookupRegionAbsId? (absIds.zip fd.regions) m.ρ).getD 0)
            ((lookupRegionAbsId? (pipeIds.zip
              (nestedInnerRegionsOf fd.regions (fd.params.map Prod.snd) fd.retTy)) r).getD 0) idx)) :
    let nestedInner := nestedInnerRegionsOf fd.regions (fd.params.map Prod.snd) fd.retTy
    let outerOf := outerRegionsOfInnerTys (fd.params.map Prod.snd) fd.retTy
    (∀ r ∈ fd.regions, ∀ p ∈ (A_in_dir r).flatMap activeBorrowMutTys,
      isNestedMutSlot p.2 = Bool.true → ctx'.resBor p.1 = resBor (L' p.1)) ∧
    (∀ r ∈ nestedInner, ∀ p ∈ P_in r, ∀ ℓ τ, p = .pendingProjLoans ℓ τ [r] → ctx'.resBor ℓ = resBor (L' ℓ)) ∧
    (∀ m ∈ muts, ctx'.resLoan m.ℓ_out = resLoan m.ℓ_pl) ∧
    (∀ r ∈ nestedInner,
      ctx'.consumers (lookupRegionAbsId? (pipeIds.zip nestedInner) r |>.getD 0) =
        [lookupRegionAbsId? (absIds.zip fd.regions) r |>.getD 0]) ∧
    (∀ r ∈ nestedInner, ∀ v, ctx'.remAbs (lookupRegionAbsId? (pipeIds.zip nestedInner) r |>.getD 0)
      (lookupRegionAbsId? (absIds.zip fd.regions) r |>.getD 0) v = remAbs r v) ∧
    (∀ r ∈ nestedInner, ctx'.remAbsShr (lookupRegionAbsId? (pipeIds.zip nestedInner) r |>.getD 0)
      (lookupRegionAbsId? (absIds.zip fd.regions) r |>.getD 0) = remAbsShr r) ∧
    (∀ r ∈ fd.regions, ∀ cid v, ctx'.remAbs (lookupRegionAbsId? (absIds.zip fd.regions) r |>.getD 0) cid v = iprop(emp)) ∧
    (∀ ρ' ∈ fd.regions, ¬ nestedInner.contains ρ' = Bool.true →
      ∀ ρ_in ∈ nestedInner, (outerOf ρ_in).contains ρ' = Bool.true →
        ctx'.remAbsShr (lookupRegionAbsId? (absIds.zip fd.regions) ρ' |>.getD 0)
          (lookupRegionAbsId? (pipeIds.zip nestedInner) ρ_in |>.getD 0) = outerChildEdgeShr ρ' ρ_in) ∧
    (∀ ρ' ∈ fd.regions, ¬ nestedInner.contains ρ' = Bool.true →
      ctx'.consumers (lookupRegionAbsId? (absIds.zip fd.regions) ρ' |>.getD 0) =
        (nestedInner.filter (fun ρ_in => (outerOf ρ_in).contains ρ')).map
          fun ρ_in => lookupRegionAbsId? (pipeIds.zip nestedInner) ρ_in |>.getD 0) ∧
    (∀ r ∈ nestedInner, ctx'.consumers (lookupRegionAbsId? (absIds.zip fd.regions) r |>.getD 0) = []) ∧
    (∀ ρ' ∈ fd.regions, ¬ nestedInner.contains ρ' = Bool.true →
      ∀ ρ_in ∈ nestedInner, (outerOf ρ_in).contains ρ' = Bool.true →
        ctx'.edgeChildTys (lookupRegionAbsId? (absIds.zip fd.regions) ρ' |>.getD 0)
          (lookupRegionAbsId? (pipeIds.zip nestedInner) ρ_in |>.getD 0) = fd.outerEdgeDataTysAt ρ' ρ_in) ∧
    (∀ r ∈ nestedInner, ctx'.childTys (lookupRegionAbsId? (absIds.zip fd.regions) r |>.getD 0) = []) ∧
    (∀ r ∈ nestedInner,
      ctx'.edgeChildTys (lookupRegionAbsId? (pipeIds.zip nestedInner) r |>.getD 0)
        (lookupRegionAbsId? (absIds.zip fd.regions) r |>.getD 0) = fd.remSlotTysFor r) ∧
    (∀ r ∈ nestedInner,
      ∀ idx (hi : idx < (muts.filter (fun m => isNestedMutSlot m.τ && m.τ.containsRegion r)).length),
        let m := (muts.filter (fun m => isNestedMutSlot m.τ && m.τ.containsRegion r))[idx]
        ctx'.loanChildSlot? m.ℓ_out = some (SlotKey.childOut
          ((lookupRegionAbsId? (absIds.zip fd.regions) m.ρ).getD 0)
          ((lookupRegionAbsId? (pipeIds.zip nestedInner) r).getD 0) idx)) :=
  mkNested_rsIris_ctx (_L := L') (A_in_dir := A_in_dir) (_A_in := fun _ => ([], [])) (_A_out := fun _ => ([], []))
    (P_in := P_in) (inBorLoans := inBorLoans) (childSlotPairs := childSlotPairs)
    hndR hsub_ni hndNI hlenA hlenP hnd_ids hmuts_nd hnd_pairs hctx'_eq
    (fun r hr p hp hnest => hinBorLoans_eq ▸ List.mem_append_left _ (List.mem_flatMap.mpr ⟨r, hr,
      List.mem_filterMap.mpr ⟨p, hp, by simp [hnest]⟩⟩))
    (fun r hr p hp ℓ τ hpeq => hinBorLoans_eq ▸ List.mem_append_right _ (List.mem_flatMap.mpr ⟨r, hr,
      List.mem_filterMap.mpr ⟨p, hp, by simp [hpeq]⟩⟩))
    (fun r hr idx hi => hchildSlotPairs_eq ▸ List.mem_flatMap.mpr ⟨r, hr, List.mem_mapIdx.mpr ⟨idx, hi, rfl⟩⟩)

omit [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem mkCallNested_pure2_dag
    {fd : FunDecl} {As : List RegionAbs} {absIds pipeIds : List AbsId}
    {A_in A_out : RegionVar → List Val × List AbsProj}
    {P_in P_out : RegionVar → List AbsProj}
    {pipeChildTys : RegionVar → List DataTy}
    {outerEdgeTys : RegionVar → RegionVar → List DataTy}
    {noPureShr : Bool}
    {ctx ctx' : NestedResCtx GF}
    {resBor : LLBC.Loan → LLBC.Val → ShrList → IProp GF}
    {resLoan : LLBC.Loan → LLBC.Val → ShrList → DataVal → IProp GF}
    {remAbs : RegionVar → List DataVal → IProp GF}
    {remAbsShr : RegionVar → IProp GF}
    {outerChildEdgeShr : RegionVar → RegionVar → IProp GF}
    {L' : Loan → LLBC.Loan} {inBorLoans : List Loan}
    {childSlotPairs : List (Loan × SlotKey)} {muts : List RetMutLeafN}
    (hctx'_eq : ctx' = callNestedCtxExt ctx resBor resLoan remAbs remAbsShr outerChildEdgeShr
      L' fd absIds pipeIds inBorLoans childSlotPairs muts)
    (hndR : fd.regions.Nodup)
    (hsub_ni : ∀ r ∈ nestedInnerRegionsOf fd.regions (fd.params.map Prod.snd) fd.retTy, r ∈ fd.regions)
    (hndNI : (nestedInnerRegionsOf fd.regions (fd.params.map Prod.snd) fd.retTy).Nodup)
    (hlenA : absIds.length = fd.regions.length)
    (hlenP : pipeIds.length = (nestedInnerRegionsOf fd.regions (fd.params.map Prod.snd) fd.retTy).length)
    (hnd_ids : (absIds ++ pipeIds).Nodup)
    (hws2 : wellShapedNested2Sig fd.regions (fd.params.map Prod.snd) fd.retTy = Bool.true)
    (hret_regs : ∀ ρ ∈ fd.retTy.nonStaticRegions, ρ ∈ fd.regions)
    (hAs_eq : As = buildNestedAbsList fd.regions
      (nestedInnerRegionsOf fd.regions (fd.params.map Prod.snd) fd.retTy)
      absIds pipeIds (outerRegionsOfInnerTys (fd.params.map Prod.snd) fd.retTy)
      (fun _ => []) (fun r => P_in r ++ P_out r)
      (fun r => (A_in r).1 ++ (A_out r).1) (fun r => (A_in r).2 ++ (A_out r).2)
      pipeChildTys outerEdgeTys noPureShr)
    (hchild_call : As.map RegionAbs.childOutTys = fd.callExpectedChildTys)
    (houter_ok : ∀ r ∈ nestedInnerRegionsOf fd.regions (fd.params.map Prod.snd) fd.retTy,
      ∀ ρ' ∈ outerRegionsOfInnerTys (fd.params.map Prod.snd) fd.retTy r,
        ρ' ∈ fd.regions ∧ !(nestedInnerRegionsOf fd.regions (fd.params.map Prod.snd) fd.retTy).contains ρ' = Bool.true)
    (hc_cons_pipe : ∀ r ∈ nestedInnerRegionsOf fd.regions (fd.params.map Prod.snd) fd.retTy,
      ctx'.consumers (lookupRegionAbsId? (pipeIds.zip
        (nestedInnerRegionsOf fd.regions (fd.params.map Prod.snd) fd.retTy)) r |>.getD 0) =
        [lookupRegionAbsId? (absIds.zip fd.regions) r |>.getD 0])
    (hc_cons_main_in : ∀ r ∈ nestedInnerRegionsOf fd.regions (fd.params.map Prod.snd) fd.retTy,
      ctx'.consumers (lookupRegionAbsId? (absIds.zip fd.regions) r |>.getD 0) = [])
    (hc_cons_outer : ∀ ρ' ∈ fd.regions, ¬ (nestedInnerRegionsOf fd.regions (fd.params.map Prod.snd) fd.retTy).contains ρ' = Bool.true →
      ctx'.consumers (lookupRegionAbsId? (absIds.zip fd.regions) ρ' |>.getD 0) =
        ((nestedInnerRegionsOf fd.regions (fd.params.map Prod.snd) fd.retTy).filter
          (fun ρ_in => (outerRegionsOfInnerTys (fd.params.map Prod.snd) fd.retTy ρ_in).contains ρ')).map
          fun ρ_in => lookupRegionAbsId? (pipeIds.zip
            (nestedInnerRegionsOf fd.regions (fd.params.map Prod.snd) fd.retTy)) ρ_in |>.getD 0) :
    ∀ B ∈ As,
      (ctx'.consumers B.absId).Nodup ∧
      (∀ cid, cid ∈ ctx'.consumers B.absId ↔ ∃ C ∈ As, C.absId = cid ∧ B.absId ∈ C.waitsOn) ∧
      (∀ cid, ctx'.edgeChildTys B.absId cid = B.edgeOutTysFor cid) ∧
      ctx'.consumers B.absId = B.consumers := by
  let paramTys := fd.params.map Prod.snd
  let nestedInner := nestedInnerRegionsOf fd.regions paramTys fd.retTy
  let outerOf := outerRegionsOfInnerTys paramTys fd.retTy
  let id_main : RegionVar → AbsId := fun r => (lookupRegionAbsId? (absIds.zip fd.regions) r).getD 0
  let id_pipe : RegionVar → AbsId := fun r => (lookupRegionAbsId? (pipeIds.zip nestedInner) r).getD 0
  have hlookup_mem_abs : ∀ ρ aid, lookupRegionAbsId? (absIds.zip fd.regions) ρ = some aid → aid ∈ absIds := by
    intro ρ aid hlk
    obtain ⟨p, hp, hpeq⟩ := List.exists_of_findSome?_eq_some hlk
    dsimp only at hpeq
    split at hpeq
    · cases hpeq; exact (List.of_mem_zip hp).1
    · cases hpeq
  have ⟨hinjM, hinjP, hdisj_MP⟩ := funSpecPostNested_rs_inj_ids hndR hndNI hlenA hlenP hnd_ids
  have hlk_pipe_some : ∀ r_in ∈ nestedInner,
      lookupRegionAbsId? (pipeIds.zip nestedInner) r_in = some (id_pipe r_in) := fun r_in hr_in => by
    obtain ⟨id_p, _, hget_p, hlk⟩ := lookupRegionAbsId?_mem_getD hndNI hlenP hr_in
    dsimp only [id_pipe]; rw [hget_p]; exact hlk
  have hlk_main_some : ∀ ρ ∈ fd.regions,
      lookupRegionAbsId? (absIds.zip fd.regions) ρ = some (id_main ρ) := fun ρ hρ => by
    obtain ⟨id_m, _, hget_m, hlk⟩ := lookupRegionAbsId?_mem_getD hndR hlenA hρ
    dsimp only [id_main]; rw [hget_m]; exact hlk
  have hni_eq : fd.nestedInnerRegions = nestedInner := by
    dsimp only [FunDecl.nestedInnerRegions, nestedInner, nestedInnerRegionsOf, paramTys]
    congr 1; funext ρ'
    dsimp only [isNestedInnerRegion, outerRegionsOfInner]
    rw [List.flatMap_map, List.flatMap_map]
  have hchild_exp :
      (fd.regions.flatMap fun ρ =>
        if nestedInner.contains ρ then [pipeChildTys ρ, []]
        else [(nestedInner.filter (fun r_in => (outerOf r_in).contains ρ)).flatMap (outerEdgeTys ρ)]) =
      (fd.regions.flatMap fun ρ =>
        if nestedInner.contains ρ then [fd.remSlotTysFor ρ, []]
        else [fd.outerChildDataTysAt ρ]) := by
    have hL : As.map RegionAbs.childOutTys =
        fd.regions.flatMap fun ρ =>
          if nestedInner.contains ρ then [pipeChildTys ρ, []]
          else [(nestedInner.filter (fun r_in => (outerOf r_in).contains ρ)).flatMap (outerEdgeTys ρ)] := by
      rw [hAs_eq]
      dsimp only [buildNestedAbsList, nestedInner, outerOf, paramTys]
      rw [List.map_flatMap]
      congr 1; funext ρ
      by_cases hc : (nestedInnerRegionsOf fd.regions (List.map Prod.snd fd.params) fd.retTy).contains ρ = Bool.true
      · simp only [hc, ↓reduceIte, List.map_cons, List.map_nil, RegionAbs.childOutTys,
          List.flatMap_cons, List.flatMap_nil, List.append_nil]
      · have hnf : (nestedInnerRegionsOf fd.regions (List.map Prod.snd fd.params) fd.retTy).contains ρ = Bool.false :=
          Bool.eq_false_iff.mpr hc
        simp only [hnf, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.map_nil, List.cons.injEq, _root_.and_true]
        dsimp only [RegionAbs.childOutTys]
        suffices hgen : ∀ l : List RegionVar, (∀ x ∈ l, x ∈ nestedInner) →
            (l.filterMap fun r_in => (lookupRegionAbsId? (pipeIds.zip nestedInner) r_in).map fun id_p => (id_p, outerEdgeTys ρ r_in)).flatMap Prod.snd =
              l.flatMap (outerEdgeTys ρ) from
          hgen _ fun x hx => (List.mem_filter.mp hx).1
        intro l hl
        induction l with
        | nil => rfl
        | cons x xs ih =>
          have hx := hl x List.mem_cons_self
          rw [List.filterMap_cons, hlk_pipe_some x hx]
          simp only [Option.map_some, List.flatMap_cons]
          congr 1
          exact ih fun y hy => hl y (List.mem_cons_of_mem _ hy)
    have hR : fd.callExpectedChildTys =
        fd.regions.flatMap fun ρ =>
          if nestedInner.contains ρ then [fd.remSlotTysFor ρ, []]
          else [fd.outerChildDataTysAt ρ] := by
      dsimp only [FunDecl.callExpectedChildTys]
      congr 1; funext ρ; rw [hni_eq]
    exact hL.symm.trans (hchild_call.trans hR)
  have hmatch_regions : ∀ rs : List RegionVar,
      ∀ f1 f2 : RegionVar → List (List DataTy),
        (∀ ρ, (f1 ρ).length = (f2 ρ).length) →
        rs.flatMap f1 = rs.flatMap f2 →
        ∀ ρ ∈ rs, f1 ρ = f2 ρ := by
    intro rs f1 f2 hlen hflat ρ hρ
    induction rs with
    | nil => cases hρ
    | cons x xs ih =>
      simp only [List.flatMap_cons] at hflat
      obtain ⟨hhead, htail⟩ := List.append_inj hflat (hlen x)
      rcases List.mem_cons.mp hρ with rfl | hρ'
      · exact hhead
      · exact ih htail hρ'
  have hper_reg : ∀ ρ ∈ fd.regions,
      (if nestedInner.contains ρ then [pipeChildTys ρ, []]
       else [(nestedInner.filter (fun r_in => (outerOf r_in).contains ρ)).flatMap (outerEdgeTys ρ)]) =
      (if nestedInner.contains ρ then [fd.remSlotTysFor ρ, []]
       else [fd.outerChildDataTysAt ρ]) :=
    hmatch_regions fd.regions _ _ (fun ρ => by split <;> rfl) hchild_exp
  have hpipe_child_eq : ∀ ρ ∈ nestedInner, pipeChildTys ρ = fd.remSlotTysFor ρ := fun ρ hρ => by
    have h := hper_reg ρ (hsub_ni ρ hρ)
    simp only [List.contains_iff_mem.mpr hρ, ↓reduceIte, List.cons.injEq, _root_.and_true] at h
    exact h
  have hflat_nil : ∀ (f : RegionVar → List DataTy) (l : List RegionVar),
      l.flatMap f = [] → ∀ x ∈ l, f x = [] := by
    intro f l hfl x hx
    induction l with
    | nil => cases hx
    | cons y ys ih =>
      simp only [List.flatMap_cons, List.append_eq_nil_iff] at hfl
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact hfl.1
      · exact ih hfl.2 hx'
  have houter_edge_eq : ∀ ρ ∈ fd.regions, ¬ nestedInner.contains ρ = Bool.true →
      ∀ r_in ∈ nestedInner, (outerOf r_in).contains ρ = Bool.true →
        outerEdgeTys ρ r_in = fd.outerEdgeDataTysAt ρ r_in := by
    intro ρ hρ hnf r_in hr_in hr_o
    have hnf_b : nestedInner.contains ρ = Bool.false := Bool.eq_false_iff.mpr hnf
    have hflat_e := hper_reg ρ hρ
    simp only [hnf_b, Bool.false_eq_true, ↓reduceIte, List.cons.injEq, _root_.and_true] at hflat_e
    let L_wait := nestedInner.filter (fun x => (outerOf x).contains ρ)
    change L_wait.flatMap (outerEdgeTys ρ) = fd.outerChildDataTysAt ρ at hflat_e
    have hr_in_wait : r_in ∈ L_wait := List.mem_filter.mpr ⟨hr_in, hr_o⟩
    have huniq : ∀ x ∈ L_wait, fd.outerEdgeDataTysAt ρ x = fd.outerChildDataTysAt ρ := by
      intro x hx
      have hxm := List.mem_filter.mp hx
      dsimp only [FunDecl.outerEdgeDataTysAt]
      exact (outActiveParent_unique_dataTys fd hws2 hret_regs hxm.1 (List.contains_iff_mem.mp hxm.2) hρ).symm
    have houter_sig : fd.outerChildDataTysAt ρ = L_wait.flatMap (fun x => fd.outerEdgeDataTysAt ρ x) := rfl
    have hlen_mul : ∀ l : List RegionVar, (∀ x ∈ l, (fd.outerEdgeDataTysAt ρ x).length = (fd.outerChildDataTysAt ρ).length) →
        (l.flatMap (fun x => fd.outerEdgeDataTysAt ρ x)).length = l.length * (fd.outerChildDataTysAt ρ).length := by
      intro l hl; induction l with
      | nil => simp
      | cons x xs ih =>
        simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.add_mul, Nat.one_mul,
          hl x List.mem_cons_self, ih fun y hy => hl y (List.mem_cons_of_mem _ hy)]
        omega
    have hlen_prod := hlen_mul L_wait (fun x hx => congrArg List.length (huniq x hx))
    rw [← houter_sig] at hlen_prod
    cases hL : L_wait with
    | nil => rw [hL] at hr_in_wait; cases hr_in_wait
    | cons x₀ xs =>
      cases xs with
      | nil =>
        rw [hL] at hr_in_wait hflat_e
        simp only [List.mem_singleton] at hr_in_wait
        subst hr_in_wait
        simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil] at hflat_e
        exact hflat_e.trans (huniq r_in (hL ▸ List.mem_cons_self)).symm
      | cons x₁ rest =>
        have hge2 : 2 ≤ L_wait.length := by rw [hL]; simp
        have hzero : (fd.outerChildDataTysAt ρ).length = 0 := by
          have : 2 * (fd.outerChildDataTysAt ρ).length ≤ L_wait.length * (fd.outerChildDataTysAt ρ).length :=
            Nat.mul_le_mul_right _ hge2
          omega
        have hnil_out : fd.outerChildDataTysAt ρ = [] := List.eq_nil_of_length_eq_zero hzero
        rw [hnil_out] at hflat_e
        rw [hflat_nil _ _ hflat_e r_in hr_in_wait, huniq r_in hr_in_wait, hnil_out]
  have hnd_abs : absIds.Nodup := (List.nodup_append.mp hnd_ids).1
  have hnd_pipe : pipeIds.Nodup := (List.nodup_append.mp hnd_ids).2.1
  have hdisj_ap : ∀ x ∈ absIds, x ∉ pipeIds :=
    fun x hx hp => (List.nodup_append.mp hnd_ids).2.2 x hx x hp rfl
  have hid_p_eq : ∀ {r}, r ∈ nestedInner → ∃ i, ∃ (hi : i < nestedInner.length),
      nestedInner[i] = r ∧ id_pipe r = pipeIds[i]'(hlenP ▸ hi) := by
    intro r hr
    obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.mp hr
    obtain ⟨_, _, hgd, hlk⟩ := lookupRegionAbsId?_mem_getD hndNI hlenP hr
    have hzip := lookupRegionAbsId?_of_nodup_zip hndNI hlenP i hi
    rw [hget] at hzip
    refine ⟨i, hi, hget, ?_⟩
    dsimp only [id_pipe]; rw [hgd]; rw [hzip] at hlk; cases hlk; rfl
  have hid_m_eq : ∀ {r}, r ∈ fd.regions → ∃ i, ∃ (hi : i < fd.regions.length),
      fd.regions[i] = r ∧ id_main r = absIds[i]'(hlenA ▸ hi) := by
    intro r hr
    obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.mp hr
    obtain ⟨_, _, hgd, hlk⟩ := lookupRegionAbsId?_mem_getD hndR hlenA hr
    have hzip := lookupRegionAbsId?_of_nodup_zip hndR hlenA i hi
    rw [hget] at hzip
    refine ⟨i, hi, hget, ?_⟩
    dsimp only [id_main]; rw [hgd]; rw [hzip] at hlk; cases hlk; rfl
  have hpipe_mem_As : ∀ r ∈ nestedInner,
      RegionAbs.mk (id_pipe r) [r] [] (P_in r ++ P_out r)
        ((outerOf r).filterMap (lookupRegionAbsId? (absIds.zip fd.regions)))
        [(id_main r, pipeChildTys r)] noPureShr ∈ As := fun r hr => by
    rw [hAs_eq]; dsimp only [buildNestedAbsList, nestedInner, outerOf, paramTys, id_pipe, id_main]
    have hr' : r ∈ nestedInnerRegionsOf fd.regions (List.map Prod.snd fd.params) fd.retTy := hr
    exact List.mem_flatMap.mpr ⟨r, hsub_ni r hr, by simp [hr']⟩
  have hmainNest_mem_As : ∀ r ∈ nestedInner,
      RegionAbs.mk (id_main r) [r] ((A_in r).1 ++ (A_out r).1) ((A_in r).2 ++ (A_out r).2)
        [id_pipe r] [] noPureShr ∈ As := fun r hr => by
    rw [hAs_eq]; dsimp only [buildNestedAbsList, nestedInner, outerOf, paramTys, id_pipe, id_main]
    have hr' : r ∈ nestedInnerRegionsOf fd.regions (List.map Prod.snd fd.params) fd.retTy := hr
    exact List.mem_flatMap.mpr ⟨r, hsub_ni r hr, by simp [hr']⟩
  intro B hB
  have hB' := hB
  rw [hAs_eq] at hB'; dsimp only [buildNestedAbsList] at hB'
  obtain ⟨r, hr, hBr⟩ := List.mem_flatMap.mp hB'
  split at hBr
  · rename_i hc
    have hr_ni : r ∈ nestedInner := List.contains_iff_mem.mp hc
    rcases List.mem_cons.mp hBr with rfl | hBr'
    · have hcons : ctx'.consumers (id_pipe r) = [id_main r] := hc_cons_pipe r hr_ni
      refine ⟨by dsimp only [id_pipe, nestedInner, paramTys] at hcons ⊢; rw [hcons]; exact List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩,
        fun cid => ?_, fun cid => ?_, ?_⟩
      · dsimp only [id_pipe, id_main, nestedInner, paramTys] at hcons ⊢
        rw [hcons, List.mem_singleton]
        constructor
        · rintro rfl
          exact ⟨_, hmainNest_mem_As r hr_ni, rfl, List.mem_singleton.mpr rfl⟩
        · rintro ⟨C, hC, rfl, hwait⟩
          have hC' := hC; rw [hAs_eq] at hC'; dsimp only [buildNestedAbsList] at hC'
          obtain ⟨ρ, hρ, hCρ⟩ := List.mem_flatMap.mp hC'
          split at hCρ
          · rename_i hcρ
            have hρ_ni : ρ ∈ nestedInner := List.contains_iff_mem.mp hcρ
            rcases List.mem_cons.mp hCρ with rfl | hCρ'
            · obtain ⟨ρ', _, hlk⟩ := List.mem_filterMap.mp hwait
              have haid := hlookup_mem_abs ρ' _ hlk
              obtain ⟨i, hi, _, hid_p⟩ := hid_p_eq hr_ni
              dsimp only [id_pipe, nestedInner, paramTys] at hid_p
              rw [hid_p] at haid
              exact False.elim (hdisj_ap _ haid (List.getElem_mem _))
            · rcases List.mem_cons.mp hCρ' with rfl | hnil
              · simp only [List.mem_singleton] at hwait
                rw [hinjP r hr_ni ρ hρ_ni hwait]
              · cases hnil
          · rcases List.mem_cons.mp hCρ with rfl | hnil
            · cases hwait
            · cases hnil
      · obtain ⟨i, hi, hget, hid_p⟩ := hid_p_eq hr_ni
        dsimp only [RegionAbs.edgeOutTysFor, id_pipe, id_main, nestedInner, paramTys] at hid_p ⊢
        rw [hctx'_eq]; dsimp only [callNestedCtxExt]
        rw [hid_p, find?_zip_fst_eq_mk hnd_pipe hlenP i (hlenP ▸ hi)]
        dsimp only; rw [hget, hpipe_child_eq r hr_ni]
        by_cases heq : ((lookupRegionAbsId? (absIds.zip fd.regions) r).getD 0 == cid) = Bool.true
        · have hce : cid = (lookupRegionAbsId? (absIds.zip fd.regions) r).getD 0 := (beq_iff_eq.mp heq).symm
          subst hce; simp
        · have hne : cid ≠ (lookupRegionAbsId? (absIds.zip fd.regions) r).getD 0 :=
            fun h => heq (beq_iff_eq.mpr h.symm)
          simp [heq, beq_eq_false_iff_ne.mpr hne]
      · dsimp only [id_pipe, nestedInner, paramTys] at hcons ⊢; rw [hcons]; rfl
    · rcases List.mem_cons.mp hBr' with rfl | hnil
      · have hcons : ctx'.consumers (id_main r) = [] := hc_cons_main_in r hr_ni
        refine ⟨by dsimp only [id_main] at hcons ⊢; rw [hcons]; exact List.nodup_nil,
          fun cid => ?_, fun cid => ?_, ?_⟩
        · dsimp only [id_main] at hcons ⊢; rw [hcons]; constructor
          · intro h; cases h
          · rintro ⟨C, hC, _, hwait⟩
            have hC' := hC; rw [hAs_eq] at hC'; dsimp only [buildNestedAbsList] at hC'
            obtain ⟨ρ, hρ, hCρ⟩ := List.mem_flatMap.mp hC'
            split at hCρ
            · rename_i hcρ
              have hρ_ni : ρ ∈ nestedInner := List.contains_iff_mem.mp hcρ
              rcases List.mem_cons.mp hCρ with rfl | hCρ'
              · obtain ⟨ρ', hρ'_o, hlk⟩ := List.mem_filterMap.mp hwait
                have ho := houter_ok ρ hρ_ni ρ' hρ'_o
                rw [hlk_main_some ρ' ho.1] at hlk
                injection hlk with hlk
                have heq_r := hinjM r hr ρ' ho.1 hlk.symm
                rw [← heq_r] at ho
                exfalso
                have hcontra := ho.2
                rw [hc] at hcontra
                cases hcontra
              · rcases List.mem_cons.mp hCρ' with rfl | hnil2
                · simp only [List.mem_singleton] at hwait
                  exact absurd hwait (hdisj_MP r hr ρ hρ_ni)
                · cases hnil2
            · rcases List.mem_cons.mp hCρ with rfl | hnil2
              · cases hwait
              · cases hnil2
        · obtain ⟨i, hi, hget, hid_m⟩ := hid_m_eq hr
          have hnot_p : absIds[i]'(hlenA ▸ hi) ∉ pipeIds := hdisj_ap _ (List.getElem_mem _)
          dsimp only [RegionAbs.edgeOutTysFor, id_main] at hid_m ⊢
          rw [hctx'_eq]; dsimp only [callNestedCtxExt]
          rw [hid_m, find?_zip_fst_none_mk hnot_p, find?_zip_fst_eq_mk hnd_abs hlenA i (hlenA ▸ hi)]
          dsimp only; rw [hget, hc]; simp only [↓reduceIte]; rfl
        · dsimp only [id_main] at hcons ⊢; rw [hcons]; rfl
      · cases hnil
  · rename_i hnf_b
    have hnf : ¬ nestedInner.contains r = Bool.true := fun h => hnf_b h
    rcases List.mem_cons.mp hBr with rfl | hnil
    · have hcons : ctx'.consumers (id_main r) =
          (nestedInner.filter (fun ρ_in => (outerOf ρ_in).contains r)).map id_pipe :=
        hc_cons_outer r hr hnf
      have hnd_filt : (nestedInner.filter (fun ρ_in => (outerOf ρ_in).contains r)).Nodup :=
        list_nodup_filter _ hndNI
      refine ⟨?_, fun cid => ?_, fun cid => ?_, ?_⟩
      · dsimp only [id_main] at hcons ⊢
        rw [hcons]
        have hmap_nd : ∀ l : List RegionVar, l.Nodup → (∀ x ∈ l, x ∈ nestedInner) → (l.map id_pipe).Nodup := by
          intro l hl hsub_l; induction l with
          | nil => exact List.nodup_nil
          | cons x xs ih =>
            obtain ⟨hx_nin, hxs⟩ := List.nodup_cons.mp hl
            refine List.nodup_cons.mpr ⟨fun hm => ?_, ih hxs fun y hy => hsub_l y (List.mem_cons_of_mem _ hy)⟩
            obtain ⟨y, hy, heq⟩ := List.mem_map.mp hm
            exact hx_nin (hinjP y (hsub_l y (List.mem_cons_of_mem _ hy)) x (hsub_l x List.mem_cons_self) heq ▸ hy)
        exact hmap_nd _ hnd_filt fun x hx => (List.mem_filter.mp hx).1
      · dsimp only [id_main] at hcons ⊢
        rw [hcons]; constructor
        · intro hmem
          obtain ⟨ρ_in, hρ_in, rfl⟩ := List.mem_map.mp hmem
          have hmem_f := List.mem_filter.mp hρ_in
          refine ⟨_, hpipe_mem_As ρ_in hmem_f.1, rfl, ?_⟩
          exact List.mem_filterMap.mpr ⟨r, List.contains_iff_mem.mp hmem_f.2, hlk_main_some r hr⟩
        · rintro ⟨C, hC, rfl, hwait⟩
          have hC' := hC; rw [hAs_eq] at hC'; dsimp only [buildNestedAbsList] at hC'
          obtain ⟨ρ, hρ, hCρ⟩ := List.mem_flatMap.mp hC'
          split at hCρ
          · rename_i hcρ
            have hρ_ni : ρ ∈ nestedInner := List.contains_iff_mem.mp hcρ
            rcases List.mem_cons.mp hCρ with rfl | hCρ'
            · obtain ⟨ρ', hρ'_o, hlk⟩ := List.mem_filterMap.mp hwait
              have ho := houter_ok ρ hρ_ni ρ' hρ'_o
              rw [hlk_main_some ρ' ho.1] at hlk
              injection hlk with hlk
              have heq_r := hinjM r hr ρ' ho.1 hlk.symm
              rw [← heq_r] at hρ'_o
              exact List.mem_map.mpr ⟨ρ, List.mem_filter.mpr ⟨hρ_ni, List.contains_iff_mem.mpr hρ'_o⟩, rfl⟩
            · rcases List.mem_cons.mp hCρ' with rfl | hnil2
              · simp only [List.mem_singleton] at hwait
                exact absurd hwait (hdisj_MP r hr ρ hρ_ni)
              · cases hnil2
          · rcases List.mem_cons.mp hCρ with rfl | hnil2
            · cases hwait
            · cases hnil2
      · let outEdges := (nestedInner.filter (fun r_in => (outerOf r_in).contains r)).filterMap fun r_in =>
          (lookupRegionAbsId? (pipeIds.zip nestedInner) r_in).map fun id_p => (id_p, outerEdgeTys r r_in)
        have hout_eq : outEdges =
            (nestedInner.filter (fun r_in => (outerOf r_in).contains r)).map fun r_in =>
              (id_pipe r_in, outerEdgeTys r r_in) := by
          dsimp only [outEdges]
          suffices hgen : ∀ l : List RegionVar, (∀ x ∈ l, x ∈ nestedInner) →
              (l.filterMap fun r_in => (lookupRegionAbsId? (pipeIds.zip nestedInner) r_in).map fun id_p => (id_p, outerEdgeTys r r_in)) =
                l.map fun r_in => (id_pipe r_in, outerEdgeTys r r_in) from
            hgen _ fun x hx => (List.mem_filter.mp hx).1
          intro l hl; induction l with
          | nil => rfl
          | cons x xs ih =>
            have hx := hl x List.mem_cons_self
            rw [List.filterMap_cons, hlk_pipe_some x hx]
            simp only [Option.map_some, List.map_cons]
            exact congrArg (_ :: ·) (ih fun y hy => hl y (List.mem_cons_of_mem _ hy))
        have hout_find : ∀ (l : List RegionVar), (∀ x ∈ l, x ∈ nestedInner) →
            ∀ cid, ((l.map fun r_in => (id_pipe r_in, outerEdgeTys r r_in)).find? (fun p => p.1 == cid)).elim [] Prod.snd =
              match l.find? (fun r_in => id_pipe r_in == cid) with
              | some r_in => outerEdgeTys r r_in
              | none => [] := by
          intro l hl cid; induction l with
          | nil => rfl
          | cons x xs ih =>
            rw [List.map_cons, List.find?_cons, List.find?_cons]
            dsimp only
            by_cases heq : (id_pipe x == cid) = Bool.true
            · simp [heq]
            · have hne : (id_pipe x == cid) = Bool.false := Bool.eq_false_iff.mpr heq
              rw [hne]; dsimp only
              exact ih fun y hy => hl y (List.mem_cons_of_mem _ hy)
        obtain ⟨i, hi, hget, hid_m⟩ := hid_m_eq hr
        have hnot_p : absIds[i]'(hlenA ▸ hi) ∉ pipeIds := hdisj_ap _ (List.getElem_mem _)
        have hn_f : nestedInner.contains r = Bool.false := Bool.eq_false_iff.mpr hnf
        dsimp only [RegionAbs.edgeOutTysFor, id_main] at hid_m ⊢
        rw [hctx'_eq]; dsimp only [callNestedCtxExt]
        rw [hid_m, find?_zip_fst_none_mk hnot_p, find?_zip_fst_eq_mk hnd_abs hlenA i (hlenA ▸ hi)]
        dsimp only; rw [hget, hn_f]; simp only [Bool.false_eq_true, ↓reduceIte]
        change _ = (outEdges.find? (fun p => p.1 == cid)).elim [] Prod.snd
        rw [hout_eq, hout_find _ (fun x hx => (List.mem_filter.mp hx).1)]
        by_cases hcp : cid ∈ pipeIds
        · obtain ⟨j, hj, hget_cp⟩ := List.mem_iff_getElem.mp hcp
          have hj_ni : j < nestedInner.length := hlenP ▸ hj
          rw [← hget_cp, find?_zip_fst_eq_mk hnd_pipe hlenP j hj]
          dsimp only
          have hcid_eq : cid = id_pipe nestedInner[j] := by
            dsimp only [id_pipe]
            rw [lookupRegionAbsId?_of_nodup_zip hndNI hlenP j hj_ni]
            exact hget_cp.symm
          subst hcid_eq
          by_cases ho : (outerOf nestedInner[j]).contains r = Bool.true
          · have ho' := ho
            dsimp only [outerOf, nestedInner, paramTys] at ho'
            simp only [ho', ↓reduceIte]
            have hfind : (nestedInner.filter (fun r_in => (outerOf r_in).contains r)).find?
                (fun r_in => id_pipe r_in == id_pipe nestedInner[j]) = some nestedInner[j] := by
              suffices hgen : ∀ l : List RegionVar, l.Nodup → (∀ x ∈ l, x ∈ nestedInner) →
                  nestedInner[j] ∈ l →
                  l.find? (fun r_in => id_pipe r_in == id_pipe nestedInner[j]) = some nestedInner[j] from
                hgen _ hnd_filt (fun x hx => (List.mem_filter.mp hx).1)
                  (List.mem_filter.mpr ⟨List.getElem_mem hj_ni, ho⟩)
              intro l hnd_l hl hmem
              induction l with
              | nil => cases hmem
              | cons y ys ih =>
                obtain ⟨hy_nin, hnd_ys⟩ := List.nodup_cons.mp hnd_l
                simp only [List.find?_cons]
                by_cases hby : (id_pipe y == id_pipe nestedInner[j]) = Bool.true
                · have heqy : y = nestedInner[j] :=
                    hinjP y (hl y List.mem_cons_self) nestedInner[j] (List.getElem_mem hj_ni) (beq_iff_eq.mp hby)
                  subst heqy; simp
                · have hne : y ≠ nestedInner[j] := fun h => by subst h; simp at hby
                  have hmem' : nestedInner[j] ∈ ys := (List.mem_cons.mp hmem).resolve_left hne.symm
                  simp only [hby]
                  exact ih hnd_ys (fun z hz => hl z (List.mem_cons_of_mem _ hz)) hmem'
            rw [hget_cp, hfind]
            exact (houter_edge_eq r hr hnf nestedInner[j] (List.getElem_mem hj_ni) ho).symm
          · have hof : (outerOf nestedInner[j]).contains r = Bool.false := Bool.eq_false_iff.mpr ho
            have hof' := hof
            dsimp only [outerOf, nestedInner, paramTys] at hof'
            simp only [hof', Bool.false_eq_true, ↓reduceIte]
            have hfind_none : (nestedInner.filter (fun r_in => (outerOf r_in).contains r)).find?
                (fun r_in => id_pipe r_in == id_pipe nestedInner[j]) = none := by
              rw [List.find?_eq_none]
              intro x hx hbeq
              have hxm := List.mem_filter.mp hx
              have heqx := hinjP x hxm.1 nestedInner[j] (List.getElem_mem hj_ni) (beq_iff_eq.mp hbeq)
              subst heqx; exact absurd hxm.2 ho
            rw [hget_cp, hfind_none]
        · rw [find?_zip_fst_none_mk hcp]
          have hfind_none : (nestedInner.filter (fun r_in => (outerOf r_in).contains r)).find?
              (fun r_in => id_pipe r_in == cid) = none := by
            rw [List.find?_eq_none]
            intro x hx hbeq
            have hxm := List.mem_filter.mp hx
            obtain ⟨_, _, _, hid_px⟩ := hid_p_eq hxm.1
            exact hcp (beq_iff_eq.mp hbeq ▸ hid_px ▸ List.getElem_mem _)
          rw [hfind_none]
      · dsimp only [id_main] at hcons ⊢
        rw [hcons]
        dsimp only [RegionAbs.consumers]
        rw [List.map_filterMap]
        suffices hgen : ∀ l : List RegionVar, (∀ x ∈ l, x ∈ nestedInner) →
            l.map id_pipe = l.filterMap fun r_in =>
              ((lookupRegionAbsId? (pipeIds.zip nestedInner) r_in).map fun id_p => (id_p, outerEdgeTys r r_in)).map Prod.fst from
          hgen _ fun x hx => (List.mem_filter.mp hx).1
        intro l hl; induction l with
        | nil => rfl
        | cons x xs ih =>
          have hx := hl x List.mem_cons_self
          simp only [List.map_cons, List.filterMap_cons, hlk_pipe_some x hx, Option.map_some]
          exact congrArg (_ :: ·) (ih fun y hy => hl y (List.mem_cons_of_mem _ hy))
    · cases hnil

theorem call_nested_post_assign_hook
    (CtxWF : NestedResCtx GF → Prop) :
    NestedCallPostHook (hlc := hlc) GF Eff CtxWF := by
  intro γt st E env bMap qTargets L_ext S_ext S_sym_ext L S S_sym uMap ctx
    fracsEnv' loanFracsEnv fracsAbsReq fracsAbsOut f_pool' ls_pool inSymBs
    Ω₀ Ω_n Ω_abs Ω' ρ_n ρ_backs dest h u fd args argVals As v_out v_p
    arg_llbcs v_ret_llbc vs_ret hv_ret dv_p backHVs shrRets inShrs symShrs allShrs
    resBor resLoan remAbs outerChildEdge remAbsShr outerChildEdgeShr R k Φ_panic Ψ
    hCtx_pres hCtxWF henv hstep_n hL_ext_dom0 hpin₀ hΩ₀ hu₀ hclean₀ hebor₀ hsbor₀
    hproj₀ hwaits₀ hpend₀ hslot₀ habs_nr₀ hstatic₀ hparams_noRef hΩ_n_abs_eq hndR hret_regs hnested hws2 hret_child hpure
    hargs hinst hchild_call habs hres hlook hoverwrite hupd hfresh hsize_p hsize_v
    hret_llbc_wf htm_ret hshr_ret hresLoan_indep hresBor_dup hresLoan_dup hback_len hρ_backs_prog hρ_backs_sym hρ_backs_anon
    hρ_backs_back_old hbind_backs hρ_peek_dest habs_n_wf hlen_p hperm_all
    hin_shr_info _hsym_shr_info hinSymBs_cov hin_projs_spine h_in_bsr h_arg_slots h_ext_pm_nest
    h_ext_pm_out h_ext_ps_out
  intro _paramTys _nestedInner _outerOf
  classical
  let nestedInner := nestedInnerRegionsOf fd.regions (fd.params.map Prod.snd) fd.retTy
  obtain ⟨absIds, pipeIds, A_in, A_out, A_in_dir, A_in_nest, P_in, P_out, pipeChildTys, outerEdgeTys, noPureShr,
      staticId, _, _, hlenA, hlenP,
      hnd_ids, hfresh_ids, hwt_args, hpin_nested, hA_in_vals, hpout_nested, _,
      hno_loan_share, hpart_ok, _, _, _, hstaticDisj, hstaticFresh, hnoStaticReg, _, hretShape, hAs_eq⟩ :=
    InstSig.abs_nested_spec hinst hnested
  let As_fin := buildNestedAbsList fd.regions (nestedInnerRegionsOf fd.regions (fd.params.map Prod.snd) fd.retTy)
    absIds pipeIds (outerRegionsOfInnerTys (fd.params.map Prod.snd) fd.retTy)
    (fun _ => []) (fun ρ => P_in ρ ++ P_out ρ)
    (fun ρ => (A_in ρ).1 ++ (A_out ρ).1) (fun ρ => (A_in ρ).2 ++ (A_out ρ).2)
    pipeChildTys outerEdgeTys noPureShr
  have hAs_filt : As.filter (!·.isStatic) = As_fin := by
    rw [hAs_eq, List.filter_append, buildNestedAbsList_filter_not_isStatic hnoStaticReg,
      mkStaticOutAbs_filter_not_isStatic, List.append_nil]
  have hsub_ni : ∀ r ∈ nestedInner, r ∈ fd.regions := fun r hr => (List.mem_filter.mp hr).1
  have hndNI : nestedInner.Nodup := list_nodup_filter _ hndR
  have hws_guards := ws2_callArgsNested_guards hws2 hnested (wellTypedArgsNested_length_eq hwt_args)
  have hnsum : (fd.params.map Prod.snd).all Ty.noNestedMutInSum = Bool.true := hws_guards.1
  have hnsum_ret : fd.retTy.noNestedMutInSum = Bool.true :=
    wellShapedNested2Sig_ret_noNestedMutInSum hnested hws2
  obtain ⟨muts, shrs, syms, symBs, hb, hm_info, he_info, hs_info, hret_pm_in, hret_ps_in, hret_vf⟩ :=
    RetOutBundleNested.exists_of_projOutputNested (hlc := hlc) (GF := GF) (γt := γt)
      hpout_nested hnsum_ret htm_ret hshr_ret
  let L' : Loan → LLBC.Loan := overrideLoanMapN L
    (muts.map (fun m => (m.ℓ_out, m.ℓ_pl)) ++ shrs.map (fun e => (e.ℓ_out, e.ℓ_pl)))
  let S' : ShrCtx := overrideShrCtxN S shrs
  let S_sym_in : SymCtx := fun σ => if Ω_n.FreshSym σ then none else S_sym σ
  let S_sym' : SymCtx := overrideSymCtxN S_sym symBs
  let ρ_abs : SemEnv Eff := SemEnv.bindValSyms (v_out.expandShrLoans As) hv_ret ρ_backs
  have hρ_abs_eq : ρ_abs = SemEnv.bindValSyms (v_out.expandShrLoans As) hv_ret ρ_backs := rfl
  obtain ⟨hΩ_fin, hu_fin, hclean_fin, hebor_fin, hsbor_fin, hproj_fin, hwaits_fin, hpend_fin, hslot_fin, habs_nr_fin⟩ :=
    mkCallNested_pure1_state_wf hΩ₀ hu₀ hclean₀ hebor₀ hsbor₀ hproj₀ hwaits₀ hpend₀ hslot₀ habs_nr₀
      hparams_noRef hnsum hndR hret_regs hws2 hargs hinst habs hres hlook hupd hfresh
  have hstatic_fin : (Ω'.set (.unnamed u) v_p).StaticRegionsWF := by
    have hwf_abs := habs ▸ hinst.preserves_staticRegionsWF (hargs.preserves_staticRegionsWF hstatic₀)
    exact (hwf_abs.of_update_not_insideAbs (hres.insideAbs_false_of_ne_imm (by decide)) hupd).set _ _
  obtain ⟨hL_ext_not, hL_ext_dom_fin⟩ :=
    mkCallNested_pure1_lext (A_out := A_out) (P_out := P_out) (pipeChildTys := pipeChildTys) (outerEdgeTys := outerEdgeTys)
      (noPureShr := noPureShr) (staticId := staticId) hL_ext_dom0 hargs hwt_args hpin_nested hA_in_vals hpout_nested hno_loan_share
      hAs_eq hb hm_info he_info habs hres hlook hupd hfresh
  obtain ⟨hAs_shape, h_exp_bind_1, hfsl_mem, hfsl_not, hperm_exp_split, h_exp_fresh,
      hsymBs_perm, hsymBs_fresh, hperm_rets, hbind_sy, hAs_nd, hAs_fresh, hAs_ls_iff, hA_in_clean⟩ :=
    mkCallNested_pure1_as_exp (Ω_n := Ω_n) (ρ_backs := ρ_backs) (A_in_dir := A_in_dir) (A_in_nest := A_in_nest)
      (P_in := P_in) (P_out := P_out) (pipeChildTys := pipeChildTys) (outerEdgeTys := outerEdgeTys)
      (noPureShr := noPureShr) (staticId := staticId) hndR hnoStaticReg hret_regs hinst
      hpin_nested hA_in_vals hpout_nested hAs_eq hb he_info hs_info
  obtain ⟨hL_old, hS_old, hS_not, hL_muts, hL_shrs, hS_shrs, hS_sym_not, hS_sym_sb, hS_sym_old,
      hL_in_dir, hL_in_nest, hL_pipe_in, hL_inShrs, hS_in, hS_sym_in_projs, hL_ext_not_l, hL_ext_not_shrs⟩ :=
    mkCallNested_pure1_overrides (L := L) (S := S) (S_sym := S_sym) (L' := L') (S' := S')
      (S_sym_in := S_sym_in) (S_sym' := S_sym')
      rfl rfl (fun σ => ⟨fun h => by dsimp only [S_sym_in]; split; rfl; contradiction,
        fun h => by dsimp only [S_sym_in]; split; contradiction; rfl⟩) rfl
      hsub_ni hpin_nested hpart_ok hno_loan_share hb hm_info he_info hsymBs_fresh hL_ext_not hin_shr_info
  obtain ⟨hL_ext_not_As, hAs_projs_some, hpin'⟩ :=
    mkCallNested_pure1_sym_fin (A_out := A_out) (P_out := P_out) (pipeChildTys := pipeChildTys)
      (outerEdgeTys := outerEdgeTys) (noPureShr := noPureShr) (staticId := staticId) (muts := muts) (shrs := shrs)
      (syms := syms) (S_sym_in := S_sym_in)
      hpin₀ hΩ₀ hnsum hargs hinst habs hres hlook hupd hΩ_fin.allUniqueAbs
      hpin_nested hA_in_vals hAs_eq hAs_shape hb hsymBs_fresh hL_ext_not hS_sym_not hS_sym_sb
      hS_sym_old hS_sym_in_projs hin_projs_spine
      (fun r hr ps_dir ps_nest projs_in pipe_in hpi => (h_arg_slots r hr ps_dir ps_nest projs_in pipe_in hpi).2.2.1)
  have hsrcTys : ∀ r ∈ fd.regions,
      fd.mainOutDataTysAt r =
        (llbcBorrowsOutListAtNested r fd.params arg_llbcs).map (fun kp => eraseTyData kp.2) ++
        (((fd.params.zip arg_llbcs).flatMap fun q => llbcMutProjSlotsAt r q.1.2 q.2) ++
          ((fd.params.zip arg_llbcs).flatMap fun q => llbcNestedParamMutSlotsAt r q.1.2 q.2)).map
          (fun q => giveBackDataTy [r] q.1) := fun r hr => by
    have hs := h_arg_slots r hr _ _ _ _ (hpin_nested r hr)
    exact mainOutDataTysAt_eq_of_h_arg_slots hlen_p hwt_args hnsum (hpin_nested r hr)
      hs.1 hs.2.2.2.1 hs.2.2.2.2.1 hs.2.2.2.2.2.2
  let id_main : RegionVar → AbsId := fun r => (lookupRegionAbsId? (absIds.zip fd.regions) r).getD 0
  let id_pipe : RegionVar → AbsId := fun r => (lookupRegionAbsId? (pipeIds.zip nestedInner) r).getD 0
  let inBorLoans : List Loan :=
    fd.regions.flatMap (fun r =>
      ((A_in_dir r).flatMap activeBorrowMutTys).filterMap (fun p =>
        if isNestedMutSlot p.2 then some p.1 else none)) ++
    nestedInner.flatMap (fun r =>
      (P_in r).filterMap fun p => match p with | .pendingProjLoans ℓ _ _ => some ℓ | _ => none)
  let childSlotPairs : List (Loan × SlotKey) :=
    nestedInner.flatMap fun r =>
      (muts.filter (fun m => isNestedMutSlot m.τ && m.τ.containsRegion r)).mapIdx fun idx m =>
        (m.ℓ_out, SlotKey.childOut (id_main m.ρ) (id_pipe r) idx)
  let ctx₀ : NestedResCtx GF :=
    callNestedCtxExt ctx resBor resLoan remAbs remAbsShr outerChildEdgeShr
      L' fd absIds pipeIds inBorLoans childSlotPairs muts
  let ctx' : NestedResCtx GF := clearStaticIdCtx staticId ctx₀
  let reqPairs : List (AbsId × FracMap) :=
    (staticId, FracMap.empty) :: ((absIds.zip fd.regions).map (fun (aid, r) =>
      (aid, shrFoldNested ((shrs.filter fun e => e.ρ == r).map fun e => (e.ρ, e.ℓ_out, e.q, e.u_pl)))) ++
    pipeIds.map (fun aid => (aid, FracMap.empty)))
  let outPairs : List (AbsId × FracMap) :=
    (staticId, FracMap.empty) :: ((absIds.zip fd.regions).map (fun (aid, r) =>
      (aid, shrFoldNested (inShrs.filter fun x => x.1 == r))) ++
    pipeIds.map (fun aid => (aid, FracMap.empty)))
  let fracsReq' : AbsId → FracMap := overrideAbsFracN fracsAbsReq reqPairs
  let fracsOut' : AbsId → FracMap := overrideAbsFracN fracsAbsOut outPairs
  let newEdges : List (HandoffEdge GF) :=
    (fd.regions.filter (fun ρ' => !nestedInner.contains ρ')).flatMap fun ρ' =>
      (nestedInner.filter (fun ρ_in => (_outerOf ρ_in).contains ρ')).map fun ρ_in =>
        ⟨id_main ρ', id_pipe ρ_in, outerChildEdge ρ' ρ_in, iprop(emp)⟩
  have hCtxWF' : CtxWF ctx' :=
    mkCallNested_pure2_ctx_wf (CtxWF := CtxWF) (staticId := staticId)
      hCtx_pres hCtxWF hresLoan_indep hresBor_dup hresLoan_dup rfl
  obtain ⟨hreq_static, hout_static, hreq_main, hout_main, hreq_pipe, hout_pipe, hreq_old, hout_old, hreq_new, hfold_As⟩ :=
    mkCallNested_pure2_fracs (fracsAbsReq := fracsAbsReq) (fracsAbsOut := fracsAbsOut)
      (inShrs := inShrs) (shrs := shrs)
      (A_in := A_in) (A_out := A_out) (P_in := P_in) (P_out := P_out)
      (pipeChildTys := pipeChildTys) (outerEdgeTys := outerEdgeTys) (noPureShr := noPureShr)
      (staticId := staticId) (reqPairs := reqPairs) (outPairs := outPairs)
      (fracsReq' := fracsReq') (fracsOut' := fracsOut')
      rfl rfl rfl rfl hndR (fun x hx => (hin_shr_info x hx).1) hndNI hlenA hlenP hnd_ids hstaticDisj hfresh_ids hstaticFresh hAs_eq
  obtain ⟨hnewEdges_wf, hnewEdges_fresh, hΩ_waits, hAs_no_wait_old⟩ :=
    mkCallNested_pure2_edges_waits (GF := GF) (outerChildEdge := outerChildEdge)
      (A_in := A_in) (A_out := A_out) (P_in := P_in) (P_out := P_out)
      (pipeChildTys := pipeChildTys) (outerEdgeTys := outerEdgeTys) (noPureShr := noPureShr)
      (staticId := staticId) (newEdges := newEdges)
      hwaits₀ hΩ_n_abs_eq hndR hsub_ni hndNI hlenA hlenP hfresh_ids hAs_eq rfl
  have hctx_old₀ :=
    mkCallNested_pure2_ctx_old (ctx := ctx) (resBor := resBor) (resLoan := resLoan)
      (remAbs := remAbs) (remAbsShr := remAbsShr) (outerChildEdgeShr := outerChildEdgeShr)
      (L' := L') (inBorLoans := inBorLoans) (childSlotPairs := childSlotPairs) (A_in := A_in)
      hΩ₀ hwaits₀ hpend₀ hΩ_n_abs_eq hargs hfresh_ids hm_info hsub_ni hpin_nested rfl rfl
  have hctx_old := hctx_old_clearStaticIdCtx hΩ_waits hstaticFresh hctx_old₀
  have harg_slots_in : ∀ r ∈ fd.regions,
      List.Forall₂ (fun kp sl => kp.1 = L sl.1 ∧ kp.2 = sl.2)
        (llbcBorrowsOutListAtNested r fd.params arg_llbcs)
        ((A_in_dir r).flatMap activeBorrowMutTys) := fun r hr =>
    (h_arg_slots r hr _ _ _ _ (hpin_nested r hr)).1
  obtain ⟨_, hnd_pairs⟩ := mkNested_rsIris_pure_aux (L := L) (L' := L') (S' := S')
    (_S_sym := S_sym_in) (S_sym_in := S_sym_in) (S_sym' := S_sym')
    (absIds := absIds) (pipeIds := pipeIds) (P_in := P_in) (P_out := P_out)
    hndNI hws2 hret_child hret_regs hpin_nested hA_in_vals hb
    (fun m hm => (hm_info m hm).1) hL_in_dir hL_inShrs hperm_all harg_slots_in
    (rfl : childSlotPairs = _)
  have houter_ok := (mkNested_pure_facts (L := L) (L' := L') (S' := S')
    (S_sym_in := S_sym_in) (S_sym' := S_sym') (absIds := absIds) (pipeIds := pipeIds) (P_in := P_in)
    hws2 hret_child hpin_nested hA_in_vals hb hL_in_dir hL_inShrs hperm_all
    harg_slots_in).2.1
  have hbind_backs_fin : bindCallBacksNestedAux fd fd.regions As_fin backHVs (bindStaticCallBacks As ρ_n) = some ρ_backs :=
    hAs_filt ▸ hbind_backs
  have hback_all := mkNested_hback_all (v_exp := v_out.expandShrLoans As) (hv_ret := hv_ret) hndR hsub_ni hndNI
    hlenA hlenP hnd_ids
    (hback_len.trans (by rw [list_filter_contains_length_eq_mk hndR hsub_ni hndNI]))
    hbind_backs_fin (rfl : As_fin = _)
  rw [← hρ_abs_eq] at hback_all
  have hid_main_ne : ∀ {r : RegionVar}, r ∈ fd.regions → id_main r ≠ staticId := fun {r} hr heq => by
    obtain ⟨aid, haid, hgd, _⟩ := lookupRegionAbsId?_mem_getD hndR hlenA hr
    dsimp only [id_main] at heq; rw [hgd] at heq
    exact hstaticDisj (heq ▸ List.mem_append_left _ haid)
  have hid_pipe_ne : ∀ {r : RegionVar}, r ∈ nestedInner → id_pipe r ≠ staticId := fun {r} hr heq => by
    obtain ⟨aid, haid, hgd, _⟩ := lookupRegionAbsId?_mem_getD hndNI hlenP hr
    dsimp only [id_pipe] at heq; rw [hgd] at heq
    exact hstaticDisj (heq ▸ List.mem_append_right _ haid)
  obtain ⟨hc1, hc2, hc3, hc_cons_pipe₀, hc_rem_pipe, hc_remShr_pipe, hc_rem_main,
      hc_remShr_outer, hc_cons_outer₀, hc_cons_main_in₀, hc_edge_outer₀, hc_child_main_in₀,
      hc_edge_pipe₀, hc_slot⟩ :=
    mkCallNested_pure2_ctx_slots (ctx := ctx) (ctx' := ctx₀) (A_in_dir := A_in_dir) (P_in := P_in)
      (resBor := resBor) (resLoan := resLoan) (remAbs := remAbs) (remAbsShr := remAbsShr)
      (outerChildEdgeShr := outerChildEdgeShr) (L' := L') (inBorLoans := inBorLoans) (childSlotPairs := childSlotPairs)
      hndR hsub_ni hndNI hlenA hlenP hnd_ids hb.muts_out_nodup hnd_pairs rfl rfl rfl
  have hc_cons_pipe : ∀ r ∈ nestedInner, ctx'.consumers (id_pipe r) = [id_main r] := fun r hr =>
    (clearStaticIdCtx_consumers_ne (hid_pipe_ne hr) ctx₀).trans (hc_cons_pipe₀ r hr)
  have hc_cons_outer : ∀ ρ' ∈ fd.regions, ¬ nestedInner.contains ρ' = Bool.true →
      ctx'.consumers (id_main ρ') =
        (nestedInner.filter (fun ρ_in => (_outerOf ρ_in).contains ρ')).map id_pipe := fun ρ' hρ' hnf =>
    (clearStaticIdCtx_consumers_ne (hid_main_ne hρ') ctx₀).trans (hc_cons_outer₀ ρ' hρ' hnf)
  have hc_cons_main_in : ∀ r ∈ nestedInner, ctx'.consumers (id_main r) = [] := fun r hr =>
    (clearStaticIdCtx_consumers_ne (hid_main_ne (hsub_ni r hr)) ctx₀).trans (hc_cons_main_in₀ r hr)
  have hc_edge_outer : ∀ ρ' ∈ fd.regions, ¬ nestedInner.contains ρ' = Bool.true →
      ∀ ρ_in ∈ nestedInner, (_outerOf ρ_in).contains ρ' = Bool.true →
        ctx'.edgeChildTys (id_main ρ') (id_pipe ρ_in) = fd.outerEdgeDataTysAt ρ' ρ_in := fun ρ' hρ' hnf ρ_in hρ_in ho =>
    (clearStaticIdCtx_edgeChildTys_ne (hid_main_ne hρ') ctx₀ (id_pipe ρ_in)).trans (hc_edge_outer₀ ρ' hρ' hnf ρ_in hρ_in ho)
  have hc_child_main_in : ∀ r ∈ nestedInner, ctx'.childTys (id_main r) = [] := fun r hr =>
    (clearStaticIdCtx_childTys_ne (hid_main_ne (hsub_ni r hr)) ctx₀).trans (hc_child_main_in₀ r hr)
  have hc_edge_pipe : ∀ r ∈ nestedInner, ctx'.edgeChildTys (id_pipe r) (id_main r) = fd.remSlotTysFor r := fun r hr =>
    (clearStaticIdCtx_edgeChildTys_ne (hid_pipe_ne hr) ctx₀ (id_main r)).trans (hc_edge_pipe₀ r hr)
  have hchild_call_fin : As_fin.map RegionAbs.childOutTys = fd.callExpectedChildTys := hAs_filt ▸ hchild_call
  have hdag_fin :=
    mkCallNested_pure2_dag (A_in := A_in) (A_out := A_out) (P_in := P_in) (P_out := P_out)
      (pipeChildTys := pipeChildTys) (outerEdgeTys := outerEdgeTys) (noPureShr := noPureShr)
      (ctx := ctx) (ctx' := ctx₀) (resBor := resBor) (resLoan := resLoan)
      (remAbs := remAbs) (remAbsShr := remAbsShr) (outerChildEdgeShr := outerChildEdgeShr)
      (L' := L') (inBorLoans := inBorLoans) (childSlotPairs := childSlotPairs) (muts := muts)
      rfl hndR hsub_ni hndNI hlenA hlenP hnd_ids hws2 hret_regs (rfl : As_fin = _) hchild_call_fin
      (fun r hr ρ' hρ' => houter_ok r hr ρ' hρ') hc_cons_pipe₀ hc_cons_main_in₀ hc_cons_outer₀
  have ⟨_, hAs_fin_mem_ids⟩ := buildNestedAbsList_nodup_absId fd.regions nestedInner absIds pipeIds
    (outerRegionsOfInnerTys (fd.params.map Prod.snd) fd.retTy) (fun _ => []) (fun r => P_in r ++ P_out r)
    (fun r => (A_in r).1 ++ (A_out r).1) (fun r => (A_in r).2 ++ (A_out r).2)
    hndR hsub_ni hndNI hlenA hlenP hnd_ids pipeChildTys outerEdgeTys noPureShr
  have hstatic_not_in_As_fin : staticId ∉ As_fin.map RegionAbs.absId := fun hm => by
    obtain ⟨B, hB, hBid⟩ := List.mem_map.mp hm
    exact hstaticDisj (hBid ▸ hAs_fin_mem_ids B hB)
  have hno_wait_static : ∀ C ∈ As_fin, staticId ∉ C.waitsOn := fun C hC hmem => by
    dsimp only [As_fin, buildNestedAbsList] at hC
    obtain ⟨ρ, _, hCρ⟩ := List.mem_flatMap.mp hC
    split at hCρ
    · rename_i hc
      have hρ_ni : ρ ∈ nestedInner := List.contains_iff_mem.mp hc
      rcases List.mem_cons.mp hCρ with rfl | hCρ'
      · obtain ⟨ρ', _, hlk⟩ := List.mem_filterMap.mp hmem
        obtain ⟨p, hp, hpeq⟩ := List.exists_of_findSome?_eq_some hlk
        dsimp only at hpeq; split at hpeq
        · cases hpeq; exact hstaticDisj (List.mem_append_left _ (List.of_mem_zip hp).1)
        · cases hpeq
      · rcases List.mem_cons.mp hCρ' with rfl | hnil
        · simp only [List.mem_singleton] at hmem
          exact hid_pipe_ne hρ_ni hmem.symm
        · cases hnil
    · rcases List.mem_cons.mp hCρ with rfl | hnil
      · cases hmem
      · cases hnil
  have hdag_As : ∀ B ∈ As,
      (ctx'.consumers B.absId).Nodup ∧
      (∀ cid, cid ∈ ctx'.consumers B.absId ↔ ∃ C ∈ As, C.absId = cid ∧ B.absId ∈ C.waitsOn) ∧
      (∀ cid, ctx'.edgeChildTys B.absId cid = B.edgeOutTysFor cid) ∧
      ctx'.consumers B.absId = B.consumers :=
    hAs_eq ▸ hdag_As_append_mkStaticOutAbs_clearStaticIdCtx hstatic_not_in_As_fin hno_wait_static hdag_fin
  have hpure_w1 : ITree.Iris.pureShrM GF Eff = Bool.true → noPureShr = Bool.false →
      (!fd.emitBack && !fd.hasNonStaticMutSignature) = Bool.true := by
    intro hm hnps
    obtain ⟨r₀, hr₀_ni⟩ := List.exists_mem_of_ne_nil _ hnested
    have hr₀_reg := hsub_ni r₀ hr₀_ni
    let A₀ : RegionAbs :=
      ⟨(lookupRegionAbsId? (pipeIds.zip (nestedInnerRegionsOf fd.regions (fd.params.map Prod.snd) fd.retTy)) r₀).getD 0,
        [r₀], [], P_in r₀ ++ P_out r₀,
        (outerRegionsOfInnerTys (fd.params.map Prod.snd) fd.retTy r₀).filterMap
          (lookupRegionAbsId? (absIds.zip fd.regions)),
        [((lookupRegionAbsId? (absIds.zip fd.regions) r₀).getD 0, pipeChildTys r₀)], noPureShr⟩
    have hA₀ : A₀ ∈ As := by
      rw [hAs_eq]; apply List.mem_append_left; dsimp only [buildNestedAbsList]
      exact List.mem_flatMap.mpr ⟨r₀, hr₀_reg, by simp [hr₀_ni, A₀]⟩
    have hA₀_ns : A₀.isStatic = Bool.false :=
      isStatic_false_of_regions_singleton_ne_call rfl (ne_staticRegion_of_mem_of_not_contains hnoStaticReg hr₀_reg)
    exact hpure A₀ hA₀ hA₀_ns hm hnps
  have h_as_fin_ent :
      nestedCallRegionsPred γt E resBor resLoan remAbs outerChildEdge remAbsShr outerChildEdgeShr
        fd arg_llbcs v_ret_llbc shrRets allShrs backHVs ⊢
        OwnAbsListNested γt E L' S' S_sym' ρ_abs ctx' fracsReq' fracsOut' As_fin
          (edgesExtraOuts newEdges) (edgesExtraIns newEdges)
          (edgesExtraShrOuts newEdges) (edgesExtraShrIns newEdges) := by
    have h_pm_nest := mkNested_arg_pm_nest (ctx' := ctx') hpin_nested h_ext_pm_nest
    have h_pm_out := mkNested_arg_pm_out hpin_nested hS_sym_in_projs h_ext_pm_out
    have h_ps_out := mkNested_arg_ps_out hpin_nested hS_sym_in_projs h_ext_ps_out
    let a := mkNested_rsArgs L L' S' S_sym_in S_sym' fd argVals arg_llbcs absIds pipeIds
      A_in A_out A_in_dir A_in_nest P_in P_out v_out v_ret_llbc hv_ret
      muts shrs syms symBs inShrs symShrs allShrs shrRets
    have hback_all' := hρ_abs_eq ▸ hback_all
    have hback_f :
        let ρ_abs' := SemEnv.bindValSyms (v_out.expandShrLoans As) hv_ret ρ_backs
        ∀ entry ∈ pairRegionsWithNestedBacks a.fd.regions a.nestedInner backHVs,
          let aid_m := lookupRegionAbsId? (a.absIds.zip a.fd.regions) entry.1 |>.getD 0
          let aid_p := lookupRegionAbsId? (a.pipeIds.zip a.nestedInner) entry.1 |>.getD 0
          if entry.2.1 then
            match entry.2.2 with
            | [bp, bm] =>
              let A_m : RegionAbs := ⟨aid_m, [entry.1], (a.A_in entry.1).1 ++ (a.A_out entry.1).1,
                (a.A_in entry.1).2 ++ (a.A_out entry.1).2, [aid_p], [], noPureShr⟩
              let srcTys := a.fd.mainOutDataTysAt entry.1
              let tgtTys := A_m.allOutSlotData.map Prod.snd
              ρ_abs'.getBack aid_p = some bp ∧
              ρ_abs'.getBack aid_m = some
                (if srcTys == tgtTys then bm else wrapNestedMainBack srcTys tgtTys bm)
            | _ => False
          else
            match entry.2.2 with
            | [bm] => ρ_abs'.getBack aid_m = some bm
            | _ => False := by
      intro ρ_abs' entry hentry
      have hr := pairRegionsWithNestedBacks_mem_fst hentry
      have hbk := hback_all' entry hentry
      dsimp only [a, mkNested_rsArgs] at hr ⊢
      rw [ite_true_mk _ _ hr]
      exact hbk
    have hc1_f : ∀ r ∈ a.fd.regions, ∀ p ∈ (a.A_in_dir r).flatMap activeBorrowMutTys,
        isNestedMutSlot p.2 = Bool.true →
        ctx'.resBor p.1 = resBor (a.L' p.1) := fun r hr p hp hnest => by
      dsimp only [a, mkNested_rsArgs] at hr hp ⊢; rw [ite_true_mk _ _ hr] at hp
      exact hc1 r hr p hp hnest
    have hc2_f : ∀ r ∈ a.nestedInner, ∀ p ∈ a.P_in r, ∀ ℓ τ, p = .pendingProjLoans ℓ τ [r] →
        ctx'.resBor ℓ = resBor (a.L' ℓ) := by
      dsimp only [a, mkNested_rsArgs]; exact hc2
    have hc3_f : ∀ m ∈ a.muts, ctx'.resLoan m.ℓ_out = resLoan m.ℓ_pl := by
      dsimp only [a, mkNested_rsArgs]; exact hc3
    have hc_cons_pipe_f : ∀ r ∈ a.nestedInner,
        ctx'.consumers (lookupRegionAbsId? (a.pipeIds.zip a.nestedInner) r |>.getD 0) =
          [lookupRegionAbsId? (a.absIds.zip a.fd.regions) r |>.getD 0] := by
      dsimp only [a, mkNested_rsArgs]; exact hc_cons_pipe
    have hc_rem_pipe_f : ∀ r ∈ a.nestedInner,
        ∀ v, ctx'.remAbs (lookupRegionAbsId? (a.pipeIds.zip a.nestedInner) r |>.getD 0)
          (lookupRegionAbsId? (a.absIds.zip a.fd.regions) r |>.getD 0) v = remAbs r v := by
      dsimp only [a, mkNested_rsArgs]; exact hc_rem_pipe
    have hc_remShr_pipe_f : ∀ r ∈ a.nestedInner,
        ctx'.remAbsShr (lookupRegionAbsId? (a.pipeIds.zip a.nestedInner) r |>.getD 0)
          (lookupRegionAbsId? (a.absIds.zip a.fd.regions) r |>.getD 0) = remAbsShr r := by
      dsimp only [a, mkNested_rsArgs]; exact hc_remShr_pipe
    have hc_rem_main_f : ∀ r ∈ a.fd.regions, ∀ cid v,
        ctx'.remAbs (lookupRegionAbsId? (a.absIds.zip a.fd.regions) r |>.getD 0) cid v = iprop(emp) := by
      dsimp only [a, mkNested_rsArgs]; exact hc_rem_main
    have hc_remShr_outer_f : ∀ ρ' ∈ a.fd.regions, ¬ a.nestedInner.contains ρ' = Bool.true →
        ∀ ρ_in ∈ a.nestedInner, (a.outerOf ρ_in).contains ρ' = Bool.true →
          ctx'.remAbsShr (lookupRegionAbsId? (a.absIds.zip a.fd.regions) ρ' |>.getD 0)
            (lookupRegionAbsId? (a.pipeIds.zip a.nestedInner) ρ_in |>.getD 0) = outerChildEdgeShr ρ' ρ_in := by
      dsimp only [a, mkNested_rsArgs]; exact hc_remShr_outer
    have hc_cons_outer_f : ∀ ρ' ∈ a.fd.regions, ¬ a.nestedInner.contains ρ' = Bool.true →
        ctx'.consumers (lookupRegionAbsId? (a.absIds.zip a.fd.regions) ρ' |>.getD 0) =
          (a.nestedInner.filter (fun ρ_in => (a.outerOf ρ_in).contains ρ')).map
            fun ρ_in => lookupRegionAbsId? (a.pipeIds.zip a.nestedInner) ρ_in |>.getD 0 := by
      dsimp only [a, mkNested_rsArgs]; exact hc_cons_outer
    have hc_cons_main_in_f : ∀ r ∈ a.nestedInner,
        ctx'.consumers (lookupRegionAbsId? (a.absIds.zip a.fd.regions) r |>.getD 0) = [] := by
      dsimp only [a, mkNested_rsArgs]; exact hc_cons_main_in
    have hc_edge_outer_f : ∀ ρ' ∈ a.fd.regions, ¬ a.nestedInner.contains ρ' = Bool.true →
        ∀ ρ_in ∈ a.nestedInner, (a.outerOf ρ_in).contains ρ' = Bool.true →
          ctx'.edgeChildTys (lookupRegionAbsId? (a.absIds.zip a.fd.regions) ρ' |>.getD 0)
            (lookupRegionAbsId? (a.pipeIds.zip a.nestedInner) ρ_in |>.getD 0) = a.fd.outerEdgeDataTysAt ρ' ρ_in := by
      dsimp only [a, mkNested_rsArgs]; exact hc_edge_outer
    have hc_child_main_in_f : ∀ r ∈ a.nestedInner,
        ctx'.childTys (lookupRegionAbsId? (a.absIds.zip a.fd.regions) r |>.getD 0) = [] := by
      dsimp only [a, mkNested_rsArgs]; exact hc_child_main_in
    have hc_edge_pipe_f : ∀ r ∈ a.nestedInner,
        ctx'.edgeChildTys (lookupRegionAbsId? (a.pipeIds.zip a.nestedInner) r |>.getD 0)
          (lookupRegionAbsId? (a.absIds.zip a.fd.regions) r |>.getD 0) = a.fd.remSlotTysFor r := by
      dsimp only [a, mkNested_rsArgs]; exact hc_edge_pipe
    have hc_slot_f : ∀ r ∈ a.nestedInner,
        ∀ idx (hi : idx < (a.muts.filter (fun m => isNestedMutSlot m.τ && m.τ.containsRegion r)).length),
          let m := (a.muts.filter (fun m => isNestedMutSlot m.τ && m.τ.containsRegion r))[idx]
          ctx'.loanChildSlot? m.ℓ_out =
            some (SlotKey.childOut (lookupRegionAbsId? (a.absIds.zip a.fd.regions) m.ρ |>.getD 0)
              (lookupRegionAbsId? (a.pipeIds.zip a.nestedInner) r |>.getD 0) idx) := by
      dsimp only [a, mkNested_rsArgs]; exact hc_slot
    have hreq_m_f : ∀ r ∈ a.fd.regions, fracsReq' (lookupRegionAbsId? (a.absIds.zip a.fd.regions) r |>.getD 0) =
        shrFoldNested ((a.shrs.filter (fun e => e.ρ == r)).map fun e => (e.ρ, e.ℓ_out, e.q, e.u_pl)) := by
      dsimp only [a, mkNested_rsArgs]; exact hreq_main
    have hout_m_f : ∀ r ∈ a.fd.regions, fracsOut' (lookupRegionAbsId? (a.absIds.zip a.fd.regions) r |>.getD 0) =
        shrFoldNested (a.inShrs.filter (fun x => x.1 == r)) := by
      dsimp only [a, mkNested_rsArgs]; exact hout_main
    have hreq_p_f : ∀ r ∈ a.nestedInner, fracsReq' (lookupRegionAbsId? (a.pipeIds.zip a.nestedInner) r |>.getD 0) = FracMap.empty := by
      dsimp only [a, mkNested_rsArgs]; exact hreq_pipe
    have hout_p_f : ∀ r ∈ a.nestedInner, fracsOut' (lookupRegionAbsId? (a.pipeIds.zip a.nestedInner) r |>.getD 0) = FracMap.empty := by
      dsimp only [a, mkNested_rsArgs]; exact hout_pipe
    have harg_pm_nest_f := mkNested_rsIris_pm_nest (GF := GF) (γt := γt) (L := L) (L' := L') (S' := S')
      (S_sym_in := S_sym_in) (S_sym' := S_sym') (ctx' := ctx') (fd := fd)
      (argVals := argVals) (arg_llbcs := arg_llbcs) (absIds := absIds) (pipeIds := pipeIds)
      (A_in := A_in) (A_out := A_out) (A_in_dir := A_in_dir) (A_in_nest := A_in_nest)
      (P_in := P_in) (P_out := P_out) (v_out := v_out) (v_ret_llbc := v_ret_llbc) (hv_ret := hv_ret)
      (muts := muts) (shrs := shrs) (syms := syms) (symBs := symBs)
      (inShrs := inShrs) (symShrs := symShrs) (allShrs := allShrs) (shrRets := shrRets)
      (a := a) rfl h_pm_nest
    have harg_pm_out_f := mkNested_rsIris_pm_out (GF := GF) (γt := γt) (L := L) (L' := L') (S' := S')
      (S_sym_in := S_sym_in) (S_sym' := S_sym') (fd := fd)
      (argVals := argVals) (arg_llbcs := arg_llbcs) (absIds := absIds) (pipeIds := pipeIds)
      (A_in := A_in) (A_out := A_out) (A_in_dir := A_in_dir) (A_in_nest := A_in_nest)
      (P_in := P_in) (P_out := P_out) (v_out := v_out) (v_ret_llbc := v_ret_llbc) (hv_ret := hv_ret)
      (muts := muts) (shrs := shrs) (syms := syms) (symBs := symBs)
      (inShrs := inShrs) (symShrs := symShrs) (allShrs := allShrs) (shrRets := shrRets)
      (a := a) rfl h_pm_out
    have harg_ps_out_f := mkNested_rsIris_ps_out (GF := GF) (γt := γt) (L := L) (L' := L') (S' := S')
      (S_sym_in := S_sym_in) (S_sym' := S_sym') (fd := fd)
      (argVals := argVals) (arg_llbcs := arg_llbcs) (absIds := absIds) (pipeIds := pipeIds)
      (A_in := A_in) (A_out := A_out) (A_in_dir := A_in_dir) (A_in_nest := A_in_nest)
      (P_in := P_in) (P_out := P_out) (v_out := v_out) (v_ret_llbc := v_ret_llbc) (hv_ret := hv_ret)
      (muts := muts) (shrs := shrs) (syms := syms) (symBs := symBs)
      (inShrs := inShrs) (symShrs := symShrs) (allShrs := allShrs) (shrRets := shrRets)
      (a := a) rfl h_ps_out
    have hret_pm_in_f := mkNested_rsIris_ret_pm_in (GF := GF) (γt := γt) (L := L) (L' := L') (S' := S')
      (S_sym_in := S_sym_in) (S_sym' := S_sym') (fd := fd)
      (argVals := argVals) (arg_llbcs := arg_llbcs) (absIds := absIds) (pipeIds := pipeIds)
      (A_in := A_in) (A_out := A_out) (A_in_dir := A_in_dir) (A_in_nest := A_in_nest)
      (P_in := P_in) (P_out := P_out) (v_out := v_out) (v_ret_llbc := v_ret_llbc) (hv_ret := hv_ret)
      (muts := muts) (shrs := shrs) (syms := syms) (symBs := symBs)
      (inShrs := inShrs) (symShrs := symShrs) (allShrs := allShrs) (shrRets := shrRets)
      (a := a) rfl hS_sym_sb hret_pm_in
    have hret_ps_in_f := mkNested_rsIris_ret_ps_in (GF := GF) (γt := γt) (L := L) (L' := L') (S' := S')
      (S_sym_in := S_sym_in) (S_sym' := S_sym') (fd := fd)
      (argVals := argVals) (arg_llbcs := arg_llbcs) (absIds := absIds) (pipeIds := pipeIds)
      (A_in := A_in) (A_out := A_out) (A_in_dir := A_in_dir) (A_in_nest := A_in_nest)
      (P_in := P_in) (P_out := P_out) (v_out := v_out) (v_ret_llbc := v_ret_llbc) (hv_ret := hv_ret)
      (muts := muts) (shrs := shrs) (syms := syms) (symBs := symBs)
      (inShrs := inShrs) (symShrs := symShrs) (allShrs := allShrs) (shrRets := shrRets)
      (a := a) rfl hS_sym_sb hret_ps_in
    have hconc := mkNested_concPerm (γt := γt) (E := E) (L := L) (L' := L') (S' := S')
      (S_sym_in := S_sym_in) (S_sym' := S_sym') (fd := fd) (argVals := argVals) (arg_llbcs := arg_llbcs)
      (absIds := absIds) (pipeIds := pipeIds) (A_in := A_in) (A_out := A_out)
      (A_in_dir := A_in_dir) (A_in_nest := A_in_nest) (P_in := P_in) (P_out := P_out)
      (v_out := v_out) (v_ret_llbc := v_ret_llbc) (hv_ret := hv_ret) (muts := muts) (shrs := shrs)
      (syms := syms) (symBs := symBs) (inShrs := inShrs) (symShrs := symShrs) (allShrs := allShrs)
      (shrRets := shrRets) (backHVs := backHVs) (resBor := resBor) (resLoan := resLoan)
      (remAbs := remAbs) (outerChildEdge := outerChildEdge)
      (remAbsShr := remAbsShr) (outerChildEdgeShr := outerChildEdgeShr) rfl
    have hAs_congr := mkNested_As_congr (rfl : As_fin = _)
    obtain ⟨hA_in_vals_mk, hL_in_mk, hL_nest_mk, hno_pl_in_mk, hin_loans_nil_mk,
        hno_triples_in_mk, hargs_slots_mk, hnest_prep_mk, hout_prep_mk, hin_bsr_mk, hlen_back_mk⟩ :=
      mkNested_rs_arg_prep (L := L) (L' := L') (S' := S') (S_sym_in := S_sym_in) (S_sym' := S_sym')
        (Ω_n := Ω_n) (fd := fd) (argVals := argVals) (arg_llbcs := arg_llbcs)
        (absIds := absIds) (pipeIds := pipeIds) (A_in := A_in) (A_out := A_out)
        (A_in_dir := A_in_dir) (A_in_nest := A_in_nest) (P_in := P_in) (P_out := P_out)
        (v_out := v_out) (v_ret_llbc := v_ret_llbc) (hv_ret := hv_ret)
        (muts := muts) (shrs := shrs) (syms := syms) (symBs := symBs)
        (inShrs := inShrs) (symShrs := symShrs) (allShrs := allShrs) (shrRets := shrRets)
        (backHVs := backHVs)
        hndR hsub_ni hndNI hws2 hret_child hback_len hpin_nested hA_in_vals
        hL_in_dir hL_in_nest (fun x hx => (hin_shr_info x hx).1) h_in_bsr h_arg_slots (a := a) rfl
    let ρ_abs' := SemEnv.bindValSyms (v_out.expandShrLoans As) hv_ret ρ_backs
    have hpipe_br := mkNested_rs_body_pipe_br (GF := GF) (γt := γt) (E := E) (ctx' := ctx')
      (fracsReq' := fracsReq') (fracsOut' := fracsOut') (backHVs := backHVs)
      (ρ_abs := ρ_abs') (resBor := resBor) (resLoan := resLoan) (remAbs := remAbs)
      (outerChildEdge := outerChildEdge) (remAbsShr := remAbsShr) (outerChildEdgeShr := outerChildEdgeShr)
      (pipeChildTys := pipeChildTys) (noPureShr := noPureShr) (a := a)
      rfl rfl hndR hndNI hlenA hlenP hnd_ids hws2 hret_child hret_regs hnoStaticReg
      hA_in_vals_mk hL_in_mk hL_pipe_in hL_inShrs hno_triples_in_mk
      (fun r hr => (hargs_slots_mk r hr).1)
      (fun r hr => ⟨(hargs_slots_mk r hr).2.1, (hargs_slots_mk r hr).2.2.1⟩)
      hb (fun m hm => (hm_info m hm).1) hperm_all hpure_w1 hback_f hc2_f hc3_f
      hc_cons_pipe_f hc_rem_pipe_f hc_remShr_pipe_f hc_remShr_outer_f hc_cons_outer_f
      hc_edge_outer_f hc_edge_pipe_f hc_slot_f hreq_p_f hout_p_f (newEdges := newEdges) rfl
    have hmainNest_br := mkNested_rs_body_mainNest_br (GF := GF) (γt := γt) (E := E) (ctx' := ctx')
      (fracsReq' := fracsReq') (fracsOut' := fracsOut') (backHVs := backHVs)
      (ρ_abs := ρ_abs') (outerChildEdge := outerChildEdge) (remAbs := remAbs)
      (remAbsShr := remAbsShr) (noPureShr := noPureShr) (a := a)
      rfl rfl hsrcTys hndR hndNI hlenA hlenP hnd_ids hws2 hret_child hret_regs hnoStaticReg
      hA_in_vals_mk hL_in_mk hL_nest_mk hL_inShrs hno_pl_in_mk hin_loans_nil_mk hno_triples_in_mk
      (fun r hr => (hargs_slots_mk r hr).1) (fun r hr => (hargs_slots_mk r hr).2.2.2)
      hnest_prep_mk hin_bsr_mk hb hL_muts hL_shrs hS_shrs hS_in hS_sym_old hperm_all hpure_w1 hback_f
      hc_cons_pipe_f hc_rem_pipe_f hc_remShr_pipe_f hc_cons_outer_f hc_cons_main_in_f
      hc_edge_outer_f hc_child_main_in_f hc_edge_pipe_f hreq_m_f hout_m_f
      harg_pm_nest_f harg_pm_out_f harg_ps_out_f hret_pm_in_f hret_ps_in_f (fun _ => rfl) (fun _ => rfl)
      (newEdges := newEdges) rfl
    have hmainOut_br := mkNested_rs_body_mainOut_br (GF := GF) (γt := γt) (E := E) (ctx' := ctx')
      (fracsReq' := fracsReq') (fracsOut' := fracsOut') (backHVs := backHVs)
      (ρ_abs := ρ_abs') (resBor := resBor) (resLoan := resLoan)
      (outerChildEdge := outerChildEdge) (outerChildEdgeShr := outerChildEdgeShr)
      (outerEdgeTys := outerEdgeTys) (noPureShr := noPureShr) (a := a)
      (fun _ => rfl) rfl rfl hndR hndNI hlenA hlenP hnd_ids hws2 hret_child hret_regs hnoStaticReg
      hA_in_vals_mk hL_in_mk hL_inShrs hno_pl_in_mk hin_loans_nil_mk hno_triples_in_mk
      (fun r hr => (hargs_slots_mk r hr).1) (fun r hr => (hargs_slots_mk r hr).2.2.2.2.2.2)
      hout_prep_mk hin_bsr_mk hb hL_muts hL_shrs hS_shrs hS_in hS_sym_old hperm_all hpure_w1 hback_f
      hc1_f hc3_f hc_cons_pipe_f hc_rem_main_f hc_remShr_outer_f hc_cons_outer_f
      hc_edge_outer_f hc_edge_pipe_f hreq_m_f hout_m_f
      harg_pm_out_f harg_ps_out_f hret_pm_in_f hret_ps_in_f (fun _ => rfl) (fun _ => rfl)
      (newEdges := newEdges) rfl
    rw [hρ_abs_eq]
    exact mkNested_rs_to_ownAbsList_finish (GF := GF) (γt := γt) (E := E) (L := L) (L' := L') (S' := S')
      (S_sym_in := S_sym_in) (S_sym' := S_sym') (ctx' := ctx')
      (fracsReq' := fracsReq') (fracsOut' := fracsOut') (fd := fd) (argVals := argVals) (arg_llbcs := arg_llbcs)
      (absIds := absIds) (pipeIds := pipeIds) (A_in := A_in) (A_out := A_out)
      (A_in_dir := A_in_dir) (A_in_nest := A_in_nest) (P_in := P_in) (P_out := P_out)
      (As := As_fin) (v_out := v_out) (v_ret_llbc := v_ret_llbc) (hv_ret := hv_ret)
      (muts := muts) (shrs := shrs) (syms := syms) (symBs := symBs)
      (inShrs := inShrs) (symShrs := symShrs) (allShrs := allShrs) (shrRets := shrRets)
      (backHVs := backHVs) (ρ_abs := ρ_abs') (resBor := resBor) (resLoan := resLoan)
      (remAbs := remAbs) (outerChildEdge := outerChildEdge) (remAbsShr := remAbsShr)
      (outerChildEdgeShr := outerChildEdgeShr) (pipeChildTys := pipeChildTys)
      (outerEdgeTys := outerEdgeTys) (noPureShr := noPureShr) (a := a) (newEdges := newEdges)
      rfl hconc hAs_congr hlen_back_mk hpipe_br hmainNest_br hmainOut_br
  have h_as_ent' :
      nestedCallRegionsPred γt E resBor resLoan remAbs outerChildEdge remAbsShr outerChildEdgeShr
        fd arg_llbcs v_ret_llbc shrRets allShrs backHVs ⊢
        OwnAbsListNested γt E L' S' S_sym' ρ_abs ctx' fracsReq' fracsOut' As
          (edgesExtraOuts newEdges) (edgesExtraIns newEdges)
          (edgesExtraShrOuts newEdges) (edgesExtraShrIns newEdges) := by
    rw [hAs_eq]
    refine h_as_fin_ent.trans ?_
    by_cases hst_nil : (A_out staticRegion).1 = []
    · simp only [hst_nil, mkStaticOutAbs, List.isEmpty_nil, ↓reduceIte, List.append_nil]
      exact BI.entails_refl
    · have hne_st : ((A_out staticRegion).1).isEmpty = Bool.false := by
        cases hlst : (A_out staticRegion).1 with
        | nil => exact absurd hlst hst_nil
        | cons _ _ => rfl
      have hex_st : ∃ A_st : RegionAbs,
          mkStaticOutAbs staticId (A_out staticRegion).1 = [A_st] ∧ A_st.absId = staticId ∧
            A_st.vals = (A_out staticRegion).1 :=
        ⟨{ absId := staticId, regions := [staticRegion], vals := (A_out staticRegion).1, projs := [] },
          by simp [mkStaticOutAbs, hne_st], rfl, rfl⟩
      obtain ⟨A_st, hmk_st, hid_st, _⟩ := hex_st
      have hwf_st := mkStaticOutAbs_staticWF (id := staticId) (hpout_nested.staticRegion_spec hretShape).2.2
        A_st (by rw [hmk_st]; exact List.mem_cons_self)
      have hA_st_mem : A_st ∈ As := by rw [hAs_eq, hmk_st]; exact List.mem_append_right _ List.mem_cons_self
      have hback_st : (ρ_abs.getBack staticId).isSome = Bool.true := by
        dsimp only [ρ_abs]; rw [getBack_bindValSyms,
          getBack_bindCallBacksNestedAux_of_not_mem hbind_backs_fin hstatic_not_in_As_fin,
          ← hid_st, getBack_bindStaticCallBacks_of_isStatic As ρ_n hAs_nd hA_st_mem hwf_st.1]; rfl
      have ⟨heo, hei, heso, hesi⟩ := edgesExtra_eq_nil_of_fresh_id newEdges staticId fun e he => by
        dsimp only [newEdges] at he
        obtain ⟨ρ', hρ', he'⟩ := List.mem_flatMap.mp he
        obtain ⟨ρ_in, hρ_in, rfl⟩ := List.mem_map.mp he'
        exact ⟨hid_main_ne (List.mem_filter.mp hρ').1, hid_pipe_ne (List.mem_filter.mp hρ_in).1⟩
      refine ownAbsListNested_append_mkStaticOutAbs_call hback_st hreq_static hout_static
        (hpout_nested.staticRegion_spec hretShape).2.2 (fun v hv => ?_) heo hei heso hesi
      rcases (hb.out_mem staticRegion v).mp hv with ⟨e, he, _, rfl⟩ | ⟨m, _, _, rfl⟩
      · refine .inr ⟨e.ℓ_out, e.v_in, rfl, fun ℓ' => ?_⟩
        have hsm := hb.shr_match e he
        cases hu : e.isUnfolded
        · simp only [hu, Bool.false_eq_true, ↓reduceIte] at hsm
          rw [hsm.1]; dsimp only [Val.mkSym]; cases e.τ.hasBorrows <;> rfl
        · simp only [hu, ↓reduceIte] at hsm
          exact (RetUnfoldedValMatch.valProps hsm.2.2.2.2).1 ℓ'
      · exact .inl ⟨m.ℓ_out, m.τ, rfl⟩
  suffices hstep :
      OwnIntermNested (GF := GF) γt E L S S_sym uMap bMap ctx fracsEnv' loanFracsEnv
          fracsAbsReq fracsAbsOut f_pool' (shrFoldNested inShrs) qTargets ls_pool inSymBs
          L_ext S_ext Ω_n ρ_n -∗
        LLBC.Iris.ownVal γt v_ret_llbc vs_ret -∗
        rawShrTokBag γt (shrRets.map fun x => (x.2.1, x.2.2.1.toShrFrac, x.2.2.2)) -∗
        nestedCallRegionsPred γt E resBor resLoan remAbs outerChildEdge
          remAbsShr outerChildEdgeShr
          fd arg_llbcs v_ret_llbc shrRets allShrs backHVs -∗
        LeanDev.ITree.Iris.wpMWith E Φ_panic
          (bindValSymsValITree (v_out.expandShrLoans As) hv_ret
            (fun ρ_sym => LeanDev.ITree.ITree.bind
              (translatePlaceUpdateITree Ω₀ dest (fun _ => .ret hv_ret) ρ_sym)
              fun dv_upd => k (ρ_sym.setVar (.prog dest.rootVar) dv_upd))
            ρ_backs)
          Ψ -∗
        LLBC.Iris.LWP γt
          ((LLBC.Iris.toRuntimePlace env (ofSymbolicPlace dest)).store (.val (.val vs_ret))) st E
          (fun w => branchPostSingleNested CtxWF γt E bMap qTargets L_ext S_ext S_sym_ext
            (Ω'.set (.unnamed u) v_p) k Φ_panic Ψ w) by
    dsimp only [nestedCallRegionsPred] at hstep
    exact hstep
  iintro Hint Hown_ret Hshr_rets Hconc Hwp_k
  ihave H_As := h_as_ent' $$ Hconc
  ihave Hshr_rets_perm := (rawShrTokBag_perm hperm_rets).mp $$ Hshr_rets
  ihave Hshr_rets_app := (rawShrTokBag_append_ns _ _).mp $$ Hshr_rets_perm
  icases Hshr_rets_app with ⟨Hshrs_full, Hsb_ret⟩
  ihave Hshrs_split := rawShrTokBag_split_ret_pool_ns shrs $$ Hshrs_full
  icases Hshrs_split with ⟨Hhalf₁, Hhalf₂⟩
  ihave Hvf_ret := hret_vf L' S' S_sym' ρ_abs.vars hL_muts
    (fun e he => ⟨hL_shrs e he, hS_shrs e he⟩) hbind_sy hS_sym_sb $$ Hhalf₁
  iapply (call_post_assign_core (L := L) (S := S) (S_sym := S_sym) (uMap := uMap)
    (st := st) (ctx := ctx) (ctx' := ctx') (fracsEnv' := fracsEnv') (loanFracsEnv := loanFracsEnv)
    (fracsAbsReq := fracsAbsReq) (fracsAbsOut := fracsAbsOut) (f_pool' := f_pool')
    (ls_pool := ls_pool) (inSymBs := inSymBs) (ρ_n := ρ_n) (vs_ret := vs_ret)
    (hv_ret := hv_ret) (dv_p := dv_p) (newEdges := newEdges) (k := k) (Φ_panic := Φ_panic) (Ψ := Ψ)
    CtxWF hCtxWF' henv hstep_n hρ_backs_prog hρ_backs_sym hρ_backs_anon
    hρ_backs_back_old hρ_peek_dest habs_n_wf habs hres hlook hoverwrite hupd hfresh hsize_p hsize_v
    hret_llbc_wf htm_ret hpin' hΩ_fin hu_fin hclean_fin hebor_fin hsbor_fin
    hproj_fin hwaits_fin hpend_fin hslot_fin habs_nr_fin hstatic_fin
    hL_ext_dom_fin hpout_nested hb hA_in_clean
    hAs_shape hL_old hS_old hS_not hL_shrs hS_shrs hS_sym_not hS_sym_sb
    hctx_old hdag_As hΩ_waits hAs_no_wait_old
    hnewEdges_wf hnewEdges_fresh hAs_nd hAs_fresh hb.symBs_nodup
    hsymBs_fresh hsymBs_perm hperm_exp_split hAs_projs_some hreq_old hout_old
    hreq_new hfold_As (fun e he => (he_info e he).2) (fun x hx => (hin_shr_info x hx).2.1)
    hAs_ls_iff hL_ext_not_As hfsl_mem hfsl_not hb.shrs_out_nodup
    hL_ext_not_l hL_ext_not_shrs h_exp_fresh h_exp_bind_1
    hρ_abs_eq) $$
    Hint H_As Hhalf₂ Hsb_ret Hown_ret Hvf_ret Hwp_k

end MkNestedCallPost

end LeanDev.LLBCSharp.IrisWP
