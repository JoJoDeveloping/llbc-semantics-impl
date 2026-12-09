import LeanDev.LLBCSharp.IrisWP.StmtSoundNested
import LeanDev.LLBCSharp.IrisWP.StmtSoundDagContract
import LeanDev.LLBCSharp.StateWF.DagWF
import LeanDev.LLBCSharp.IrisWP.OwnStateNestedShrSpine
import LeanDev.LLBCSharp.IrisWP.StmtSoundNestedPairInner

/-!
# Stage 2b General-DAG Return Installation & Edge-Matching Bridge (`StmtSoundDagOut`)

Standalone companion module to `StmtSoundDagContract` and `StmtSoundNested` for general DAG calls
(`InstSigDag` / `SymEvalStmtITree.callSymbolicDag`), independent of `ProjInputDag`:

- **Section 1:** Pure & `ShrTokMatch` helpers for `ProjOutputDag` and `llbcDag*` extractors.
- **Section 2 (`RetOutBundleDag` & `RetOutBundleDag.exists_of_projOutputDag`):** installs
  caller-side `ProjOutputDag Ω retTy v_out A_out P_out` against `TyMatchesLLBCDag`, `llbcShrLeavesDag`,
  `llbcLoansAt`, `llbcDagPendingBorrowsAt`, `llbcDagRetMutProjSlotsAt`, `llbcDagAdtShrSlotsAt`,
  and `OwnValFrac` across arbitrary `.refMut` depth, multi-inner, and multi-outer returns.
- **Section 3 (`edgeOutTys` / `buildDagAbsList` / child-edge bridge):** unpacks `hedge_call`
  (`As.map (fun A => A.edgeOutTys.map Prod.snd) = fd.callExpectedEdgeTysDag`) across
  `buildDagAbsList` and bridges `ConcreteAbsInterpDagPipeG` / `ConcreteAbsInterpDagMainG`
  (`concreteChildEdgesIn`, `concreteChildEdgesOut`, pure-shared edges) to
  `absChildOutInputs` / `absChildOutOutputs` / `absChildOutShrInputs` / `absChildOutShrOutputs`.
-/

namespace LeanDev.LLBCSharp.IrisWP

open _root_.Iris _root_.Iris.Std _root_.Iris.Algebra _root_.Iris.BI
open _root_.Iris.ProofMode
open LeanDev.LLBCSharp

section DagOutAndEdgeBridge

variable {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]

/-! ## Section 1: Pure & `ShrTokMatch` Helpers for DAG Return Installation -/

private theorem hasBorrows_false_imp_flatMut_dagOut :
    ∀ {τ : Ty}, τ.hasBorrows = Bool.false → τ.flatMut = Bool.true
  | .bool, _ | .int, _ | .unit, _ | .rawPtr _, _ => rfl
  | .pair _ _, h | .sum _ _, h => by
    simp only [Ty.hasBorrows, Bool.or_eq_false_iff] at h
    simp [Ty.flatMut, hasBorrows_false_imp_flatMut_dagOut h.1,
      hasBorrows_false_imp_flatMut_dagOut h.2]
  | .ref _ _, h | .refMut _ _, h => by simp [Ty.hasBorrows] at h
  | .unsafeCell _, h => by simp only [Ty.hasBorrows] at h; simp [Ty.flatMut, h]
  | .adt s, h => by
    simp only [Ty.hasBorrows, LLBC.AdtSpec.hasBorrows_eq, Bool.or_eq_false_iff] at h
    simp [Ty.flatMut, LLBC.AdtSpec.flatMut_eq, h.2]

private theorem hasNestedMutDag_false_of_canUnfoldShared_out :
    ∀ {τ : Ty}, τ.canUnfoldShared = Bool.true → τ.hasNestedMutDag = Bool.false := by
  intro τ
  induction τ with
  | bool | int | unit => intro _; rfl
  | pair τ₀ τ₁ ih₀ ih₁ =>
    intro h
    simp only [Ty.canUnfoldShared, Bool.and_eq_true] at h
    simp [Ty.hasNestedMutDag, ih₀ h.1, ih₁ h.2]
  | ref _ τ ih => exact ih
  | rawPtr _ | refMut _ _ | sum _ _ | unsafeCell _ | adt _ =>
    intro h; simp [Ty.canUnfoldShared] at h

private theorem hasMutBorrows_false_of_canUnfoldShared_out :
    ∀ {τ : Ty}, τ.canUnfoldShared = Bool.true → τ.hasMutBorrows = Bool.false := by
  intro τ
  induction τ with
  | bool | int | unit => intro _; rfl
  | pair τ₀ τ₁ ih₀ ih₁ =>
    intro h
    simp only [Ty.canUnfoldShared, Bool.and_eq_true] at h
    simp [Ty.hasMutBorrows, ih₀ h.1, ih₁ h.2]
  | ref _ τ ih => exact ih
  | rawPtr _ | refMut _ _ | sum _ _ | unsafeCell _ | adt _ =>
    intro h; simp [Ty.canUnfoldShared] at h

private theorem hasRef_of_canUnfoldShared_of_hasBorrows_out :
    ∀ {τ : Ty}, τ.canUnfoldShared = Bool.true → τ.hasBorrows = Bool.true → τ.hasRef = Bool.true
  | .bool, _, hb | .int, _, hb | .unit, _, hb => by simp [Ty.hasBorrows] at hb
  | .rawPtr _, hu, _ | .unsafeCell _, hu, _ | .refMut _ _, hu, _ | .sum _ _, hu, _ | .adt _, hu, _ => by
    simp [Ty.canUnfoldShared] at hu
  | .ref _ _, _, _ => rfl
  | .pair _ _, hu, hb => by
    simp only [Ty.canUnfoldShared, Bool.and_eq_true] at hu
    simp only [Ty.hasBorrows, Bool.or_eq_true] at hb
    rcases hb with h0 | h1
    · simp [Ty.hasRef, hasRef_of_canUnfoldShared_of_hasBorrows_out hu.1 h0]
    · simp [Ty.hasRef, hasRef_of_canUnfoldShared_of_hasBorrows_out hu.2 h1]

private theorem llbcShrLeavesDag_eq_nil_of_hasRef_false_out :
    ∀ {τ : Ty} {v : LLBC.Val} {hv : DataVal},
      τ.hasRef = Bool.false → llbcShrLeavesDag τ v hv = []
  | .pair _ _, v, hv, hnr => by
    simp only [Ty.hasRef, Bool.or_eq_false_iff] at hnr
    cases v <;> cases hv <;> simp [llbcShrLeavesDag, llbcShrLeavesDag_eq_nil_of_hasRef_false_out hnr.1,
      llbcShrLeavesDag_eq_nil_of_hasRef_false_out hnr.2]
  | .sum _ _, v, hv, hnr => by
    simp only [Ty.hasRef, Bool.or_eq_false_iff] at hnr
    cases v <;> cases hv <;> simp [llbcShrLeavesDag, llbcShrLeavesDag_eq_nil_of_hasRef_false_out hnr.1,
      llbcShrLeavesDag_eq_nil_of_hasRef_false_out hnr.2]
  | .ref _ _, _, _, hnr => by simp [Ty.hasRef] at hnr
  | .refMut _ _, v, _, hnr => by
    cases v with
    | borrowMut _ _ =>
      dsimp only [Ty.hasRef] at hnr; dsimp only [llbcShrLeavesDag]; simp only [hnr, Bool.false_eq_true, ↓reduceIte]
    | _ => rfl
  | .bool, _, _, _ | .int, _, _, _ | .unit, _, _, _
  | .rawPtr _, _, _, _ | .unsafeCell _, _, _, _ | .adt _, _, _, _ => rfl

private theorem llbcDagParamMutSlotsAt_eq_nil_of_flatMut_out {r : RegionVar} :
    ∀ {τ : Ty} {v : LLBC.Val}, τ.flatMut = Bool.true → llbcDagParamMutSlotsAt r τ v = [] := by
  intro τ
  induction τ with
  | pair _ _ ih₀ ih₁ =>
    intro v hf; cases v with
    | pair _ _ =>
      simp only [Ty.flatMut, Bool.and_eq_true] at hf
      simp [llbcDagParamMutSlotsAt, ih₀ hf.1, ih₁ hf.2]
    | _ => rfl
  | refMut _ _ _ =>
    intro v hf; cases v with
    | borrowMut _ _ =>
      simp only [Ty.flatMut, Bool.not_eq_true'] at hf
      simp [llbcDagParamMutSlotsAt, hf]
    | _ => rfl
  | bool | int | unit | rawPtr _ | ref _ _ | sum _ _ | adt _ | unsafeCell _ =>
    intro v _; cases v <;> rfl

private theorem llbcDagRetMutProjSlotsAt_eq_nil_of_flatMut_out {r : RegionVar}
    {τ : Ty} {v : LLBC.Val} (hf : τ.flatMut = Bool.true) :
    llbcDagRetMutProjSlotsAt r τ v = [] := by
  cases τ <;> cases v <;> simp only [llbcDagRetMutProjSlotsAt]
  all_goals try rfl
  · exact llbcDagParamMutSlotsAt_eq_nil_of_flatMut_out hf
  · simp only [Ty.flatMut, Bool.not_eq_true'] at hf
    simp [llbcDagParamMutSlotsAt, hf]

private theorem llbcDagPendingLoansAt_eq_nil_of_flatMut_out {r : RegionVar} :
    ∀ {τ : Ty} {v : LLBC.Val}, τ.flatMut = Bool.true → llbcDagPendingLoansAt r τ v = [] := by
  intro τ
  induction τ with
  | pair _ _ ih₀ ih₁ =>
    intro v hf; cases v with
    | pair _ _ =>
      simp only [Ty.flatMut, Bool.and_eq_true] at hf
      simp [llbcDagPendingLoansAt, ih₀ hf.1, ih₁ hf.2]
    | _ => rfl
  | refMut _ _ _ =>
    intro v hf; cases v with
    | borrowMut _ _ =>
      simp only [Ty.flatMut, Bool.not_eq_true'] at hf
      simp [llbcDagPendingLoansAt, hf]
    | _ => rfl
  | bool | int | unit | rawPtr _ | ref _ _ | sum _ _ | adt _ | unsafeCell _ =>
    intro v _; cases v <;> rfl

private theorem llbcDagPendingBorrowsAt_eq_nil_of_flatMut_out {r : RegionVar}
    {τ : Ty} {v : LLBC.Val} (hf : τ.flatMut = Bool.true) :
    llbcDagPendingBorrowsAt r τ v = [] := by
  cases τ <;> cases v <;> simp only [llbcDagPendingBorrowsAt]
  all_goals try rfl
  · exact llbcDagPendingLoansAt_eq_nil_of_flatMut_out hf
  · simp only [Ty.flatMut, Bool.not_eq_true'] at hf
    simp [llbcDagPendingLoansAt, hf]

private theorem llbcDagAdtShrSlotsAt_eq_nil_of_flatMut_out {r : RegionVar} :
    ∀ {τ : Ty} {v : LLBC.Val}, τ.flatMut = Bool.true → llbcDagAdtShrSlotsAt r τ v = [] := by
  intro τ
  induction τ with
  | pair _ _ ih₀ ih₁ =>
    intro v hf; cases v with
    | pair _ _ =>
      simp only [Ty.flatMut, Bool.and_eq_true] at hf
      simp [llbcDagAdtShrSlotsAt, ih₀ hf.1, ih₁ hf.2]
    | _ => rfl
  | refMut _ _ _ =>
    intro v hf; cases v with
    | borrowMut _ _ =>
      simp only [Ty.flatMut, Bool.not_eq_true'] at hf
      simp [llbcDagAdtShrSlotsAt, hf]
    | _ => rfl
  | bool | int | unit | rawPtr _ | ref _ _ | sum _ _ | adt _ | unsafeCell _ =>
    intro v _; cases v <;> rfl

private theorem llbcMutProjSlotsAt_eq_nil_of_canUnfoldShared_out {r : RegionVar} :
    ∀ {τ : Ty} {v : LLBC.Val}, τ.canUnfoldShared = Bool.true → llbcMutProjSlotsAt r τ v = [] := by
  intro τ
  induction τ with
  | pair _ _ ih₀ ih₁ =>
    intro v hc; cases v with
    | pair _ _ =>
      simp only [Ty.canUnfoldShared, Bool.and_eq_true] at hc
      simp [llbcMutProjSlotsAt, ih₀ hc.1, ih₁ hc.2]
    | _ => rfl
  | sum _ _ | adt _ => intro v hc; simp [Ty.canUnfoldShared] at hc
  | bool | int | unit | rawPtr _ | ref _ _ | refMut _ _ | unsafeCell _ =>
    intro v _; cases v <;> rfl

private theorem llbcLoansAt_eq_nil_of_canUnfoldShared_out {r : RegionVar} :
    ∀ {τ : Ty} {v : LLBC.Val}, τ.canUnfoldShared = Bool.true → llbcLoansAt r τ v = [] := by
  intro τ
  induction τ with
  | pair _ _ ih₀ ih₁ =>
    intro v hc; cases v with
    | pair _ _ =>
      simp only [Ty.canUnfoldShared, Bool.and_eq_true] at hc
      simp [llbcLoansAt, ih₀ hc.1, ih₁ hc.2]
    | _ => rfl
  | refMut _ _ => intro v hc; simp [Ty.canUnfoldShared] at hc
  | bool | int | unit | rawPtr _ | ref _ _ | sum _ _ | adt _ | unsafeCell _ =>
    intro v _; cases v <;> rfl

private theorem shrTokMatch_regions_subset_of_symTyMatchesShr :
    ∀ (τ : Ty) (u : LLBC.Val) (hv : DataVal)
      (xs : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val)),
      SymTyMatchesShr τ u hv →
      ShrTokMatch xs (llbcShrLeaves τ u hv) →
      ∀ x ∈ xs, τ.containsRegion x.1 = Bool.true
  | _, _, _, xs, .bool _, hsm => by
    rw [llbcShrLeaves_eq_nil_of_hasBorrows_false rfl, ShrTokMatch.nil_iff] at hsm
    subst hsm; intro _ hx; cases hx
  | _, _, _, xs, .int _, hsm => by
    rw [llbcShrLeaves_eq_nil_of_hasBorrows_false rfl, ShrTokMatch.nil_iff] at hsm
    subst hsm; intro _ hx; cases hx
  | _, _, _, xs, .unit, hsm => by
    rw [llbcShrLeaves_eq_nil_of_hasBorrows_false rfl, ShrTokMatch.nil_iff] at hsm
    subst hsm; intro _ hx; cases hx
  | _, _, _, xs, .rawPtr _ _ _, hsm => by
    rw [llbcShrLeaves_eq_nil_of_hasBorrows_false rfl, ShrTokMatch.nil_iff] at hsm
    subst hsm; intro _ hx; cases hx
  | _, _, _, xs, .unsafeCell _ _, hsm => by
    dsimp only [llbcShrLeaves] at hsm; rw [ShrTokMatch.nil_iff] at hsm
    subst hsm; intro _ hx; cases hx
  | _, _, _, xs, .adt _ _ _, hsm => by
    dsimp only [llbcShrLeaves] at hsm; rw [ShrTokMatch.nil_iff] at hsm
    subst hsm; intro _ hx; cases hx
  | _, _, _, xs, @SymTyMatchesShr.pair τ₀ τ₁ u₀ u₁ hv₀ hv₁ h0 h1, hsm => by
    dsimp only [llbcShrLeaves] at hsm
    obtain ⟨xs₀, xs₁, hp, hsm0, hsm1⟩ := hsm.split_append
    intro x hx
    rcases List.mem_append.mp (hp ▸ hx) with hx0 | hx1
    · simp [Ty.containsRegion, shrTokMatch_regions_subset_of_symTyMatchesShr τ₀ u₀ hv₀ xs₀ h0 hsm0 x hx0]
    · simp [Ty.containsRegion, shrTokMatch_regions_subset_of_symTyMatchesShr τ₁ u₁ hv₁ xs₁ h1 hsm1 x hx1]
  | _, _, _, xs, @SymTyMatchesShr.left τ₀ τ₁ u₀ _ hv₀ h0 _, hsm => by
    intro x hx
    simp [Ty.containsRegion, shrTokMatch_regions_subset_of_symTyMatchesShr τ₀ u₀ hv₀ xs h0 hsm x hx]
  | _, _, _, xs, @SymTyMatchesShr.right τ₀ τ₁ u₁ _ hv₁ h1 _, hsm => by
    intro x hx
    simp [Ty.containsRegion, shrTokMatch_regions_subset_of_symTyMatchesShr τ₁ u₁ hv₁ xs h1 hsm x hx]
  | _, _, _, [], @SymTyMatchesShr.ref _ _ _ _ _, hsm => by
    simp [llbcShrLeaves] at hsm
  | _, _, _, x :: rest, @SymTyMatchesShr.ref ρ τ₀ ℓ hv ht, hsm => by
    rcases x with ⟨r_x, ℓ_x, q_x, u_x⟩
    rw [llbcShrLeaves, ShrTokMatch_cons_cons] at hsm
    cases hb : τ₀.hasBorrows
    · simp only [hb, Ty.hasRef_eq_false_of_hasBorrows_false hb,
        Bool.false_eq_true, ↓reduceIte, ShrTokMatch.nil_iff] at hsm
      rcases hsm with ⟨rfl, _, _, _, rfl⟩
      intro y hy; rw [List.mem_singleton] at hy; subst hy; simp [Ty.containsRegion]
    · simp only [hb, ↓reduceIte] at hsm
      rcases hsm with ⟨rfl, rfl, ⟨hsym_u, _⟩, hsz_u, htail⟩
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hy_r
      · simp [Ty.containsRegion]
      · cases hhr : τ₀.hasRef
        · simp only [hhr, Bool.false_eq_true, ↓reduceIte, ShrTokMatch.nil_iff] at htail
          subst htail; cases hy_r
        · simp only [hhr, ↓reduceIte] at htail
          cases hsp : splitCallShrFor τ₀ u_x rest with
          | none => rw [hsp] at htail; cases htail
          | some p =>
            rcases p with ⟨xs_sub, xs_after⟩
            rw [hsp] at htail; dsimp only at htail; rw [ShrTokMatch.nil_iff] at htail
            rcases htail with ⟨hsub, rfl⟩
            have happ := (splitShrListFor_eq_some_append _ hsp).1
            rw [List.append_nil] at happ
            have hlen_sub : xs_sub.length = rest.length := congrArg List.length happ
            rw [← happ] at hy_r
            simp [Ty.containsRegion, shrTokMatch_regions_subset_of_symTyMatchesShr τ₀ u_x hv xs_sub hsym_u hsub y hy_r]
  | _, _, _, xs, @SymTyMatchesShr.refMut ρ τ₀ ℓ u_in hv _ _ _ _ _ fplain fbor, hsm => by
    dsimp only [llbcShrLeaves] at hsm
    cases hhr : τ₀.hasRef
    · simp only [hhr, Bool.false_eq_true, ↓reduceIte, ShrTokMatch.nil_iff] at hsm
      subst hsm; intro _ hx; cases hx
    · simp only [hhr, ↓reduceIte] at hsm
      have hb : τ₀.hasBorrows = Bool.true := by
        cases hb₀ : τ₀.hasBorrows
        · simp [Ty.hasRef_eq_false_of_hasBorrows_false hb₀] at hhr
        · rfl
      intro x hx
      simp [Ty.containsRegion, shrTokMatch_regions_subset_of_symTyMatchesShr τ₀ u_in hv xs (fbor hb) hsm x hx]
termination_by τ _ _ xs _ _ => sizeOf τ + xs.length
decreasing_by
  all_goals simp_wf
  · have : xs₀.length ≤ xs.length := by
      have := congrArg List.length hp; rw [List.length_append] at this; omega
    have hlt : 0 < sizeOf τ₁ := by cases τ₁ <;> simp <;> omega
    omega
  · have : xs₁.length ≤ xs.length := by
      have := congrArg List.length hp; rw [List.length_append] at this; omega
    have hlt : 0 < sizeOf τ₀ := by cases τ₀ <;> simp <;> omega
    omega
  · have : 0 < sizeOf τ₁ := by cases τ₁ <;> simp <;> omega
    omega
  · have : 0 < sizeOf τ₀ := by cases τ₀ <;> simp <;> omega
    omega
  · simp [sizeOf]; omega
  · omega

private theorem shrTokMatch_regions_subset_of_tyMatchesLLBCDag :
    ∀ (τ : Ty) (v_llbc : LLBC.Val) (hv : DataVal)
      (xs : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val)),
      TyMatchesLLBCDag τ v_llbc hv →
      ShrTokMatch xs (llbcShrLeavesDag τ v_llbc hv) →
      ∀ x ∈ xs, τ.containsRegion x.1 = Bool.true
  | _, _, _, xs, .plain hnb _, hsm => by
    rw [llbcShrLeavesDag_eq_llbcShrLeaves, llbcShrLeaves_eq_nil_of_hasBorrows_false hnb, ShrTokMatch.nil_iff] at hsm
    subst hsm; intro _ hx; cases hx
  | _, _, _, xs, @TyMatchesLLBCDag.pair τ₀ τ₁ _ _ _ _ h0 h1, hsm => by
    rw [llbcShrLeavesDag_eq_llbcShrLeaves] at hsm
    dsimp only [llbcShrLeaves] at hsm
    obtain ⟨xs₀, xs₁, hp, hsm0, hsm1⟩ := hsm.split_append
    intro x hx
    rcases List.mem_append.mp (hp ▸ hx) with hx0 | hx1
    · simp [Ty.containsRegion, shrTokMatch_regions_subset_of_tyMatchesLLBCDag τ₀ _ _ xs₀ h0
        (by rwa [llbcShrLeavesDag_eq_llbcShrLeaves]) x hx0]
    · simp [Ty.containsRegion, shrTokMatch_regions_subset_of_tyMatchesLLBCDag τ₁ _ _ xs₁ h1
        (by rwa [llbcShrLeavesDag_eq_llbcShrLeaves]) x hx1]
  | _, _, _, xs, @TyMatchesLLBCDag.left τ₀ τ₁ _ _ _ h0 _, hsm => by
    intro x hx
    simp [Ty.containsRegion, shrTokMatch_regions_subset_of_tyMatchesLLBCDag τ₀ _ _ xs h0 hsm x hx]
  | _, _, _, xs, @TyMatchesLLBCDag.right τ₀ τ₁ _ _ _ h1 _, hsm => by
    intro x hx
    simp [Ty.containsRegion, shrTokMatch_regions_subset_of_tyMatchesLLBCDag τ₁ _ _ xs h1 hsm x hx]
  | _, _, _, xs, .«mut» hnb _, hsm => by
    rw [llbcShrLeavesDag_eq_llbcShrLeaves, llbcShrLeaves, Ty.hasRef_eq_false_of_hasBorrows_false hnb] at hsm
    simp only [Bool.false_eq_true, ↓reduceIte, ShrTokMatch.nil_iff] at hsm
    subst hsm; intro _ hx; cases hx
  | _, _, _, xs, @TyMatchesLLBCDag.mutProj ρ' τ_in _ v_in_llbc hv hbor hshape hsym, hsm => by
    rw [llbcShrLeavesDag_eq_llbcShrLeaves] at hsm
    dsimp only [llbcShrLeaves] at hsm
    cases hhr : τ_in.hasRef
    · simp only [hhr, Bool.false_eq_true, ↓reduceIte, ShrTokMatch.nil_iff] at hsm
      subst hsm; intro _ hx; cases hx
    · simp only [hhr, ↓reduceIte] at hsm
      have htm_in := TyMatchesLLBCDag.of_symTyMatchesOwn hsym hshape
      intro x hx
      simp [Ty.containsRegion, shrTokMatch_regions_subset_of_tyMatchesLLBCDag τ_in v_in_llbc hv xs htm_in
        (by rwa [llbcShrLeavesDag_eq_llbcShrLeaves]) x hx]
  | _, _, _, xs, .shr hnb, hsm => by
    rw [llbcShrLeavesDag_eq_llbcShrLeaves] at hsm
    cases xs with
    | nil => simp [llbcShrLeaves] at hsm
    | cons x rest =>
      rw [llbcShrLeaves, ShrTokMatch_cons_cons] at hsm
      simp only [hnb, Ty.hasRef_eq_false_of_hasBorrows_false hnb,
        Bool.false_eq_true, ↓reduceIte, ShrTokMatch.nil_iff] at hsm
      rcases hsm with ⟨rfl, _, _, _, rfl⟩
      intro y hy; rw [List.mem_singleton] at hy; subst hy; simp [Ty.containsRegion]
  | _, _, _, xs, @TyMatchesLLBCDag.shrProj ρ₀ τ₀ ℓ_pl hv hbor hflat hdt, hsm => by
    rw [llbcShrLeavesDag_eq_llbcShrLeaves] at hsm
    cases xs with
    | nil => simp [llbcShrLeaves] at hsm
    | cons x rest =>
      rcases x with ⟨r_x, ℓ_x, q_x, u_x⟩
      rw [llbcShrLeaves, ShrTokMatch_cons_cons] at hsm
      simp only [hbor, ↓reduceIte] at hsm
      rcases hsm with ⟨rfl, rfl, ⟨hsym_u, _⟩, hsz_u, htail⟩
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hy_r
      · simp [Ty.containsRegion]
      · cases hhr : τ₀.hasRef
        · simp only [hhr, Bool.false_eq_true, ↓reduceIte, ShrTokMatch.nil_iff] at htail
          subst htail; cases hy_r
        · simp only [hhr, ↓reduceIte] at htail
          cases hsp : splitCallShrFor τ₀ u_x rest with
          | none => rw [hsp] at htail; cases htail
          | some p =>
            rcases p with ⟨xs_sub, xs_after⟩
            rw [hsp] at htail; dsimp only at htail; rw [ShrTokMatch.nil_iff] at htail
            rcases htail with ⟨hsub, rfl⟩
            have happ := (splitShrListFor_eq_some_append _ hsp).1
            rw [List.append_nil] at happ; rw [← happ] at hy_r
            simp [Ty.containsRegion, shrTokMatch_regions_subset_of_symTyMatchesShr τ₀ u_x hv xs_sub hsym_u hsub y hy_r]
  | _, _, _, xs, .adt _ _ _ _, hsm => by
    rw [llbcShrLeavesDag_eq_llbcShrLeaves] at hsm
    dsimp only [llbcShrLeaves] at hsm; rw [ShrTokMatch.nil_iff] at hsm
    subst hsm; intro _ hx; cases hx
termination_by τ _ _ xs _ _ => sizeOf τ + xs.length
decreasing_by
  all_goals simp_wf
  · have : xs₀.length ≤ xs.length := by
      have := congrArg List.length hp; rw [List.length_append] at this; omega
    have hlt : 0 < sizeOf τ₁ := by cases τ₁ <;> simp <;> omega
    omega
  · have : xs₁.length ≤ xs.length := by
      have := congrArg List.length hp; rw [List.length_append] at this; omega
    have hlt : 0 < sizeOf τ₀ := by cases τ₀ <;> simp <;> omega
    omega
  · have : 0 < sizeOf τ₁ := by cases τ₁ <;> simp <;> omega
    omega
  · have : 0 < sizeOf τ₀ := by cases τ₀ <;> simp <;> omega
    omega
  · omega

/-! ## Section 2: `RetOutBundleDag` & `RetOutBundleDag.exists_of_projOutputDag` -/

/-- Caller-side direct mutable borrow leaf installed from `ProjOutputDag`. -/
structure RetMutLeafDag where
  ρ : RegionVar
  τ : Ty
  ℓ_out : Loan
  ℓ_pl : LLBC.Loan
  σ : SymId
  v_in_llbc : LLBC.Val
  hv : DataVal
  hn : τ.hasBorrows = Bool.false ∨
    (τ.hasBorrows = Bool.true ∧ τ.nestedMutShapeOk = Bool.true ∧
      τ.noRefInRef = Bool.true ∧ τ.containsRegion ρ = Bool.false)

/-- Caller-side shared borrow leaf installed from `ProjOutputDag`. -/
structure RetShrLeafDag where
  ρ : RegionVar
  τ : Ty
  ℓ_out : Loan
  ℓ_pl : LLBC.Loan
  q : PosFrac
  u_pl : LLBC.Val
  hv : DataVal
  isInRet : Bool
  v_in : Val
  isFlatShr : Bool
  σ_flat : SymId
  h_flat_eq : isFlatShr = Bool.true → v_in = Val.mkSym σ_flat τ
  h_flat_ok : isFlatShr = Bool.true →
    τ.flatMut = Bool.true ∧ τ.noRefInRef = Bool.true ∧ τ.hasTopRef = Bool.false ∧ u_pl.sizeof = τ.sizeof
  h_unf_ok : isFlatShr = Bool.false →
    τ.hasBorrows = Bool.true ∧ τ.canUnfoldShared = Bool.true ∧ u_pl.sizeof = τ.sizeof

/-- Caller-side plain symbolic leaf installed from `ProjOutputDag`. -/
structure RetSymLeafDag where
  σ : SymId
  τ : Ty
  hv : DataVal
  hdt : DataValHasTy hv (eraseTyData τ)

/-- Caller-side borrow-bearing symbolic leaf installed from `ProjOutputDag`. -/
structure RetSymBLeafDag where
  σ : SymId
  τ : Ty
  hv : DataVal
  real : SymReal
  shrRets : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val)
  isOwned : Bool
  hshape : τ.nestedMutShapeOk = Bool.true
  hnoRefInRef : τ.noRefInRef = Bool.true
  hbor : τ.hasBorrows = Bool.true
  hregs : ∀ x ∈ shrRets, τ.containsRegion x.1 = Bool.true
  real_wf : match real with
    | .owned lv shrOrig =>
      SymTyMatchesOwn τ lv hv ∧ SymShrTokMatch shrOrig (symShrLeaves τ lv hv) ∧
        ShrTokMatch shrRets (llbcShrLeavesDag τ lv hv) ∧
        shrOrig = shrRets.map (fun x => (x.2.1, x.2.2.1, x.2.2.2)) ∧
        lv.sizeof = τ.sizeof ∧ isOwned = Bool.true
    | .shared u_pl shrOrig =>
      τ.flatMut = Bool.true ∧ τ.hasTopRef = Bool.false ∧
        shrOrig = [] ∧ shrRets = [] ∧
        SymTyMatchesShr τ u_pl hv ∧ u_pl.sizeof = τ.sizeof ∧ isOwned = Bool.false

/-- Structural unfolding proof tying a `sharedUnfold` inner value `v_in` to extracted
    `syms` and `shrs` leaves. -/
inductive RetUnfoldedValMatchDag (syms : List RetSymLeafDag) (shrs : List RetShrLeafDag) :
    Ty → Val → LLBC.Val → DataVal → Prop where
  | sym {τ : Ty} {σ : SymId} {u_pl : LLBC.Val} {hv : DataVal} :
      τ.hasBorrows = Bool.false → τ.canUnfoldShared = Bool.true →
      (σ, τ, hv) ∈ syms.map (fun s => (s.σ, s.τ, s.hv)) →
      OwnPlainValTy τ u_pl hv → u_pl.sizeof = τ.sizeof →
      RetUnfoldedValMatchDag syms shrs τ (.sym σ τ) u_pl hv
  | pair {τ₀ τ₁ : Ty} {v₀ v₁ : Val} {u₀ u₁ : LLBC.Val} {hv₀ hv₁ : DataVal} :
      RetUnfoldedValMatchDag syms shrs τ₀ v₀ u₀ hv₀ →
      RetUnfoldedValMatchDag syms shrs τ₁ v₁ u₁ hv₁ →
      RetUnfoldedValMatchDag syms shrs (.pair τ₀ τ₁) (.pair v₀ v₁) (.pair u₀ u₁) (.pair hv₀ hv₁)
  | borrowShr {ρ₀ : RegionVar} {τ_in : Ty} {ℓ_out : Loan} {ℓ_pl : LLBC.Loan} {hv : DataVal} :
      (ℓ_out, ℓ_pl, hv, τ_in) ∈ shrs.map (fun e => (e.ℓ_out, e.ℓ_pl, e.hv, e.τ)) →
      RetUnfoldedValMatchDag syms shrs (.ref ρ₀ τ_in) (.borrowShr ℓ_out τ_in) (.borrowShr ℓ_pl) hv

theorem RetUnfoldedValMatchDag.mono {syms syms' : List RetSymLeafDag} {shrs shrs' : List RetShrLeafDag}
    (hsy : ∀ s ∈ syms, s ∈ syms')
    (hsh : ∀ x ∈ shrs.map (fun e => (e.ℓ_out, e.ℓ_pl, e.hv, e.τ)),
      x ∈ shrs'.map (fun e => (e.ℓ_out, e.ℓ_pl, e.hv, e.τ))) :
    ∀ {τ : Ty} {v : Val} {u_pl : LLBC.Val} {hv : DataVal},
      RetUnfoldedValMatchDag syms shrs τ v u_pl hv → RetUnfoldedValMatchDag syms' shrs' τ v u_pl hv
  | _, _, _, _, .sym hnb hunf hm hp hsz => .sym hnb hunf (by
      obtain ⟨s, hs, hseq⟩ := List.mem_map.mp hm
      simp only [Prod.mk.injEq] at hseq
      rcases hseq with ⟨rfl, rfl, rfl⟩
      exact List.mem_map_of_mem (hsy s hs)) hp hsz
  | _, _, _, _, .pair h0 h1 => .pair (h0.mono hsy hsh) (h1.mono hsy hsh)
  | _, _, _, _, .borrowShr hm => .borrowShr (hsh _ hm)

private theorem ownPlainValTy_to_shrPlainValTy_of_canUnfoldShared :
    ∀ {τ : Ty} {v_llbc : LLBC.Val} {hv : DataVal},
      τ.canUnfoldShared = Bool.true → OwnPlainValTy τ v_llbc hv → ShrPlainValTy τ v_llbc hv
  | _, _, _, _, .bool b => .bool b
  | _, _, _, _, .int n => .int n
  | _, _, _, _, .unit => .unit
  | _, _, _, hu, .pair h0 h1 => by
    simp only [Ty.canUnfoldShared, Bool.and_eq_true] at hu
    exact .pair (ownPlainValTy_to_shrPlainValTy_of_canUnfoldShared hu.1 h0)
      (ownPlainValTy_to_shrPlainValTy_of_canUnfoldShared hu.2 h1)
  | _, _, _, hu, .rawPtr _ _ _ | _, _, _, hu, .unsafeCell _
  | _, _, _, hu, .adt _ _ | _, _, _, hu, .left _ _ | _, _, _, hu, .right _ _ => by
    simp [Ty.canUnfoldShared] at hu

theorem RetUnfoldedValMatchDag.to_valMatchesLLBCShr {L' : Loan → LLBC.Loan} {S' : ShrCtx}
    {S_sym' : SymCtx} {ρ_abs : DataEnv}
    {syms : List RetSymLeafDag} {shrs : List RetShrLeafDag}
    (hsyms : ∀ s ∈ syms, ρ_abs.lookup? (.sym s.σ) = some s.hv)
    (hshrs : ∀ e ∈ shrs, L' e.ℓ_out = e.ℓ_pl ∧ S' e.ℓ_out = some (e.u_pl, e.hv)) :
    ∀ {τ : Ty} {v : Val} {u_pl : LLBC.Val} {hv : DataVal},
      RetUnfoldedValMatchDag syms shrs τ v u_pl hv →
      ValMatchesLLBCShr L' S' ρ_abs v u_pl hv S_sym'
  | _, _, _, _, .sym _ hunf hm hown hsz => by
    obtain ⟨s, hs, hseq⟩ := List.mem_map.mp hm
    simp only [Prod.mk.injEq] at hseq
    rcases hseq with ⟨rfl, rfl, rfl⟩
    exact ⟨hsyms s hs, ownPlainValTy_to_shrPlainValTy_of_canUnfoldShared hunf hown, hsz⟩
  | _, _, _, _, .pair h0 h1 =>
    ⟨_, _, _, _, rfl, rfl, h0.to_valMatchesLLBCShr hsyms hshrs, h1.to_valMatchesLLBCShr hsyms hshrs⟩
  | _, _, _, _, .borrowShr hm => by
    obtain ⟨e, he, hseq⟩ := List.mem_map.mp hm
    simp only [Prod.mk.injEq] at hseq
    rcases hseq with ⟨rfl, rfl, rfl, rfl⟩
    obtain ⟨hL, hS⟩ := hshrs e he
    exact ⟨e.u_pl, by simp [hL], hS⟩

theorem rawShrTok_split_half_dag {γt : LLBC.ThreadId} (ℓ_pl : LLBC.Loan) (q : PosFrac) (u_pl : LLBC.Val) :
    rawShrTok (GF := GF) γt ℓ_pl q.toShrFrac u_pl ⊢
      rawShrTok γt ℓ_pl q.half.toShrFrac u_pl ∗ rawShrTok γt ℓ_pl q.half.toShrFrac u_pl := by
  dsimp only [rawShrTok]
  iintro ⟨%a_pl, Htok, #Haddr⟩
  icases (shrLoanTokFrac_half (GF := GF)).mp $$ Htok with ⟨H₁, H₂⟩
  have hhalf : q.toShrFrac.half = q.half.toShrFrac := Subtype.ext rfl
  rw [hhalf]
  isplitl [H₁]
  · iexists a_pl; iframe H₁ Haddr
  · iexists a_pl; iframe H₂ Haddr

theorem rawShrTokBag_split_half_dag {γt : LLBC.ThreadId} (shrs : List RetShrLeafDag) :
    rawShrTokBag (GF := GF) γt (shrs.map fun e => (e.ℓ_pl, e.q.toShrFrac, e.u_pl)) ⊢
      rawShrTokBag γt (shrs.map fun e => (e.ℓ_pl, e.q.half.toShrFrac, e.u_pl)) ∗
      rawShrTokBag γt (shrs.map fun e => (e.ℓ_pl, e.q.half.toShrFrac, e.u_pl)) := by
  induction shrs with
  | nil =>
    dsimp only [List.map, rawShrTokBag]; iintro _; isplitl []
    · ipureintro; trivial
    · ipureintro; trivial
  | cons e rest ih =>
    dsimp only [List.map, rawShrTokBag]
    iintro ⟨Hhd, Htl⟩
    icases rawShrTok_split_half_dag e.ℓ_pl e.q e.u_pl $$ Hhd with ⟨Hh1, Hh2⟩
    icases ih $$ Htl with ⟨Ht1, Ht2⟩
    isplitl [Hh1 Ht1]; · iframe Hh1 Ht1
    · iframe Hh2 Ht2

theorem rawShrTokBag_split_ret_pool_dag {γt : LLBC.ThreadId} (shrs : List RetShrLeafDag) :
    rawShrTokBag (GF := GF) γt (shrs.map fun e => (e.ℓ_pl, e.q.toShrFrac, e.u_pl)) ⊢
      rawShrTokBag γt ((shrs.filter RetShrLeafDag.isInRet).map fun e => (e.ℓ_pl, e.q.half.toShrFrac, e.u_pl)) ∗
      rawShrTokBag γt (shrs.map fun e => (e.ℓ_pl, (if e.isInRet then e.q.half else e.q).toShrFrac, e.u_pl)) := by
  induction shrs with
  | nil => dsimp only [List.filter, List.map, rawShrTokBag]; iintro _; isplitl [] <;> (ipureintro; trivial)
  | cons e rest ih =>
    cases hr : e.isInRet
    · simp only [List.filter_cons, hr, Bool.false_eq_true, ↓reduceIte, List.map_cons]
      dsimp only [rawShrTokBag]
      iintro ⟨Hhd, Hrest⟩
      icases ih $$ Hrest with ⟨Hret, Hpool⟩
      isplitl [Hret]; · iexact Hret
      · iframe Hhd Hpool
    · simp only [List.filter_cons, hr, ↓reduceIte, List.map_cons]
      dsimp only [rawShrTokBag]
      iintro ⟨Hhd, Hrest⟩
      icases rawShrTok_split_half_dag e.ℓ_pl e.q e.u_pl $$ Hhd with ⟨H₁, H₂⟩
      icases ih $$ Hrest with ⟨Hret, Hpool⟩
      isplitl [H₁ Hret]; · iframe H₁ Hret
      · iframe H₂ Hpool

/-- Combined invariant bundle for caller-side `ProjOutputDag` return installation. -/
structure RetOutBundleDag (τ : Ty) (v_out : Val)
    (A_out : RegionVar → List Val × List AbsProj)
    (P_out : RegionVar → List AbsProj)
    (v_llbc : LLBC.Val) (hv : DataVal)
    (shrRets : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val))
    (muts : List RetMutLeafDag) (shrs : List RetShrLeafDag)
    (syms : List RetSymLeafDag) (symBs : List RetSymBLeafDag) : Prop where
  mut_llbc : ∀ r, llbcLoansAt r τ v_llbc =
    (muts.filter (fun m => m.ρ == r)).map fun m => (m.ℓ_pl, m.τ)
  mut_A : ∀ r, (A_out r).1.flatMap activeLoanMutTys =
    (muts.filter (fun m => m.ρ == r)).map fun m => (m.ℓ_out, m.τ)
  pipe_projs_eq : ∀ r, P_out r =
    (muts.filter fun m => isNestedMutSlot m.τ && m.τ.containsRegion r).map fun m =>
      .pendingProjBorrows m.ℓ_out m.τ [r]
  pipe_llbc_eq : ∀ r, llbcDagPendingBorrowsAt r τ v_llbc =
    (muts.filter fun m => isNestedMutSlot m.τ && m.τ.containsRegion r).map fun m =>
      (m.ℓ_pl, m.τ)
  mut_in : ∀ r w, w ∈ (A_out r).1 ↔
    (∃ e ∈ shrs, e.ρ = r ∧ w = .loanShr e.ℓ_out e.v_in) ∨
    (∃ m ∈ muts, m.ρ = r ∧ w = .loanMut m.ℓ_out m.τ)
  shr_perm : shrRets.Perm
    ((shrs.map fun e => (e.ρ, e.ℓ_pl, e.q, e.u_pl)) ++ symBs.flatMap RetSymBLeafDag.shrRets)
  muts_nodup : (muts.map RetMutLeafDag.ℓ_out).Nodup
  shrs_nodup : (shrs.map RetShrLeafDag.ℓ_out).Nodup
  disj_mut_shr : ∀ m ∈ muts, ∀ e ∈ shrs, m.ℓ_out ≠ e.ℓ_out
  syms_nodup : (syms.map RetSymLeafDag.σ).Nodup
  symBs_nodup : (symBs.map RetSymBLeafDag.σ).Nodup
  disj_sym_symB : ∀ s ∈ syms, ∀ b ∈ symBs, s.σ ≠ b.σ
  mut_symB : ∀ m ∈ muts, m.τ.hasBorrows = Bool.true →
    ∃ b ∈ symBs, b.σ = m.σ ∧ b.τ = m.τ ∧ b.hv = m.hv ∧ b.isOwned = Bool.true ∧
      ∃ shrOrig, b.real = .owned m.v_in_llbc shrOrig
  symB_projs_mem : ∀ r p, p ∈ (A_out r).2 ↔
    ∃ b ∈ symBs, b.isOwned = Bool.true ∧ b.τ.containsRegion r = Bool.true ∧ p = .projLoans b.σ b.τ [r]
  projLoans_len : ∀ r, ((A_out r).2.filterMap AbsProj.projLoansSlotData?).length =
    (llbcMutProjSlotsAt r τ v_llbc ++ llbcDagRetMutProjSlotsAt r τ v_llbc).length
  valAllSymBs_perm : ((symBs.filter RetSymBLeafDag.isOwned).map RetSymBLeafDag.σ).Perm (valAllSymBs v_out)
  flat_shr_refs : ∀ e ∈ shrs, e.isFlatShr = Bool.true →
    (e.τ.hasBorrows = Bool.false →
      ShrPlainValTy e.τ e.u_pl e.hv ∧
      ∃ s ∈ syms, s.σ = e.σ_flat ∧ s.τ = e.τ ∧ s.hv = e.hv) ∧
    (e.τ.hasBorrows = Bool.true →
      SymTyMatchesShr e.τ e.u_pl e.hv ∧
      ∃ b ∈ symBs, b.σ = e.σ_flat ∧ b.τ = e.τ ∧ b.hv = e.hv ∧ b.isOwned = Bool.false ∧
        b.real = .shared e.u_pl [])
  unf_shr_refs : ∀ e ∈ shrs, e.isFlatShr = Bool.false →
    TyMatchesLLBCDag e.τ e.u_pl e.hv ∧
    RetUnfoldedValMatchDag syms shrs e.τ e.v_in e.u_pl e.hv
  unfolded_val : τ.canUnfoldShared = Bool.true → RetUnfoldedValMatchDag syms shrs τ v_out v_llbc hv
  sym_occurs : ∀ s ∈ syms, v_out.containsSym s.σ = Bool.true ∨ AbsMapDag.containsSym A_out s.σ
  symB_occurs : ∀ b ∈ symBs, v_out.containsSym b.σ = Bool.true ∨ AbsMapDag.containsSym A_out b.σ
  bind_syms_aux : ∀ (fuel : Nat) (As : List RegionAbs) (ρ : DataEnv),
    shrs.length ≤ fuel →
    (∀ e ∈ shrs, As.findSome? (fun A => A.vals.findSome? (Val.findSharedLoan? e.ℓ_out)) =
      some e.v_in) →
    (∀ s ∈ syms, (bindValSymsData (v_out.expandShrLoansAux As fuel) hv ρ).lookup? (.sym s.σ) = some s.hv) ∧
    (∀ b ∈ symBs, (bindValSymsData (v_out.expandShrLoansAux As fuel) hv ρ).lookup? (.sym b.σ) = some b.hv) ∧
    (∀ y, (∀ s ∈ syms, y ≠ .sym s.σ) → (∀ b ∈ symBs, y ≠ .sym b.σ) →
      (bindValSymsData (v_out.expandShrLoansAux As fuel) hv ρ).lookup? y = ρ.lookup? y)
  valAllSymBs_perm_aux : ∀ (fuel : Nat) (As : List RegionAbs),
    shrs.length ≤ fuel →
    (∀ e ∈ shrs, As.findSome? (fun A => A.vals.findSome? (Val.findSharedLoan? e.ℓ_out)) =
      some e.v_in) →
    (valAllSymBs (v_out.expandShrLoansAux As fuel)).Perm (symBs.map RetSymBLeafDag.σ)

private theorem val_containsLoanShr_of_findSharedLoan?_out {ℓ : Loan} :
    ∀ {v w : Val}, v.findSharedLoan? ℓ = some w → v.containsLoanShr ℓ = Bool.true
  | .loanShr ℓ₀ w₀, _, h => by
    change (if ℓ₀ == ℓ then some w₀ else w₀.findSharedLoan? ℓ) = some _ at h
    split at h
    · rename_i hb; simp only [beq_iff_eq] at hb; subst hb; simp [Val.containsLoanShr]
    · simp [Val.containsLoanShr, val_containsLoanShr_of_findSharedLoan?_out h]
  | .pair v₀ v₁, _, h => by
    dsimp only [Val.findSharedLoan?] at h
    cases hf : v₀.findSharedLoan? ℓ with
    | some _ => simp [Val.containsLoanShr, val_containsLoanShr_of_findSharedLoan?_out hf]
    | none => rw [hf] at h; simp [Val.containsLoanShr, val_containsLoanShr_of_findSharedLoan?_out h]
  | .left v₀ _, _, h | .right v₀ _, _, h | .borrowMut _ v₀, _, h => by
    dsimp only [Val.findSharedLoan?] at h
    simp [Val.containsLoanShr, val_containsLoanShr_of_findSharedLoan?_out h]
  | .lit _, _, h | .rawPtr _ _ _, _, h | .bot _, _, h | .borrowShr _ _, _, h
  | .loanMut _ _, _, h | .borrowRes _ _, _, h | .sym _ _, _, h
  | .symB _ _, _, h | .ignored _, _, h => by cases h

private theorem ret_shrs_length_le_absListLoanShrCount_dag
    {shrs : List RetShrLeafDag} {As : List RegionAbs}
    (hnd : (shrs.map RetShrLeafDag.ℓ_out).Nodup)
    (hexp : ∀ e ∈ shrs, As.findSome? (fun A => A.vals.findSome? (Val.findSharedLoan? e.ℓ_out)) =
      some e.v_in) :
    shrs.length ≤ absListLoanShrCount As := by
  have hmem : ∀ ℓ ∈ shrs.map RetShrLeafDag.ℓ_out,
      ∃ A ∈ As, ∃ z ∈ A.vals, z.containsLoanShr ℓ = Bool.true := by
    intro ℓ hℓ
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hℓ
    have hf := hexp e he
    obtain ⟨A, hA, hfA⟩ := List.exists_of_findSome?_eq_some hf
    obtain ⟨z, hz, hfz⟩ := List.exists_of_findSome?_eq_some hfA
    exact ⟨A, hA, z, hz, val_containsLoanShr_of_findSharedLoan?_out hfz⟩
  simpa using absListLoanShrCount_ge_of_nodup_loans hnd hmem

theorem RetOutBundleDag.bind_syms {τ : Ty} {v_out : Val}
    {A_out : RegionVar → List Val × List AbsProj} {P_out : RegionVar → List AbsProj}
    {v_llbc : LLBC.Val} {hv : DataVal}
    {shrRets : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val)}
    {muts : List RetMutLeafDag} {shrs : List RetShrLeafDag}
    {syms : List RetSymLeafDag} {symBs : List RetSymBLeafDag}
    (hb : RetOutBundleDag τ v_out A_out P_out v_llbc hv shrRets muts shrs syms symBs)
    (As : List RegionAbs) (ρ : DataEnv)
    (hexp : ∀ e ∈ shrs, As.findSome? (fun A => A.vals.findSome? (Val.findSharedLoan? e.ℓ_out)) =
      some e.v_in) :
    (∀ s ∈ syms, (bindValSymsData (v_out.expandShrLoans As) hv ρ).lookup? (.sym s.σ) = some s.hv) ∧
    (∀ b ∈ symBs, (bindValSymsData (v_out.expandShrLoans As) hv ρ).lookup? (.sym b.σ) = some b.hv) ∧
    (∀ y, (∀ s ∈ syms, y ≠ .sym s.σ) → (∀ b ∈ symBs, y ≠ .sym b.σ) →
      (bindValSymsData (v_out.expandShrLoans As) hv ρ).lookup? y = ρ.lookup? y) :=
  hb.bind_syms_aux (absListLoanShrCount As + 1) As ρ
    (Nat.le_trans (ret_shrs_length_le_absListLoanShrCount_dag hb.shrs_nodup hexp) (Nat.le_succ _))
    hexp

theorem RetOutBundleDag.valAllSymBs_perm_expand {τ : Ty} {v_out : Val}
    {A_out : RegionVar → List Val × List AbsProj} {P_out : RegionVar → List AbsProj}
    {v_llbc : LLBC.Val} {hv : DataVal}
    {shrRets : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val)}
    {muts : List RetMutLeafDag} {shrs : List RetShrLeafDag}
    {syms : List RetSymLeafDag} {symBs : List RetSymBLeafDag}
    (hb : RetOutBundleDag τ v_out A_out P_out v_llbc hv shrRets muts shrs syms symBs)
    (As : List RegionAbs)
    (hexp : ∀ e ∈ shrs, As.findSome? (fun A => A.vals.findSome? (Val.findSharedLoan? e.ℓ_out)) =
      some e.v_in) :
    (valAllSymBs (v_out.expandShrLoans As)).Perm (symBs.map RetSymBLeafDag.σ) :=
  hb.valAllSymBs_perm_aux (absListLoanShrCount As + 1) As
    (Nat.le_trans (ret_shrs_length_le_absListLoanShrCount_dag hb.shrs_nodup hexp) (Nat.le_succ _))
    hexp

private theorem hasTopRef_false_flatMut_imp_hasRef_false :
    ∀ {τ : Ty}, τ.flatMut = Bool.true → τ.hasTopRef = Bool.false → τ.hasRef = Bool.false
  | .bool, _, _ | .int, _, _ | .unit, _, _ | .rawPtr _, _, _ | .adt _, _, _ => rfl
  | .pair _ _, hf, ht => by
    simp only [Ty.flatMut, Bool.and_eq_true] at hf
    simp only [Ty.hasTopRef, Bool.or_eq_false_iff] at ht
    simp [Ty.hasRef, hasTopRef_false_flatMut_imp_hasRef_false hf.1 ht.1,
      hasTopRef_false_flatMut_imp_hasRef_false hf.2 ht.2]
  | .sum _ _, hf, ht => by
    simp only [Ty.flatMut, Bool.and_eq_true] at hf
    simp only [Ty.hasTopRef, Bool.or_eq_false_iff] at ht
    simp [Ty.hasRef, hasTopRef_false_flatMut_imp_hasRef_false hf.1 ht.1,
      hasTopRef_false_flatMut_imp_hasRef_false hf.2 ht.2]
  | .ref _ _, _, ht => by simp [Ty.hasTopRef] at ht
  | .refMut _ _, hf, _ => by
    simp only [Ty.flatMut, Bool.not_eq_true'] at hf
    simp [Ty.hasRef, Ty.hasRef_eq_false_of_hasBorrows_false hf]
  | .unsafeCell _, hf, _ => by
    simp only [Ty.flatMut, Bool.not_eq_true'] at hf
    simp [Ty.hasRef]

private theorem shrPlainValTy_valHasType :
    ∀ {τ : Ty} {u : LLBC.Val} {hv : DataVal}, ShrPlainValTy τ u hv → DataValHasTy hv (eraseTyData τ)
  | _, _, _, .bool b => .litBool b
  | _, _, _, .int n => .litInt n
  | _, _, _, .unit => .litUnit
  | _, _, _, .rawPtr bi off _ => .rawPtr bi off
  | _, _, _, .unsafeCell _ cid _ => .cellId cid
  | _, _, _, .adt hmv => .adt rfl hmv
  | _, _, _, .pair h0 h1 => .pair (shrPlainValTy_valHasType h0) (shrPlainValTy_valHasType h1)
  | _, _, _, .left h _ => .inl (shrPlainValTy_valHasType h)
  | _, _, _, .right h _ => .inr (shrPlainValTy_valHasType h)

private theorem adtShrSlotsAt_eq_nil_of_containsRegion_false_out {r : RegionVar} :
    ∀ {τ : Ty} {v : LLBC.Val}, τ.containsRegion r = Bool.false → adtShrSlotsAt r τ v = [] := by
  intro τ
  induction τ with
  | pair _ _ ih₀ ih₁ =>
    intro v hc; cases v with
    | pair _ _ =>
      simp only [Ty.containsRegion, Bool.or_eq_false_iff] at hc
      simp [adtShrSlotsAt, ih₀ hc.1, ih₁ hc.2]
    | _ => rfl
  | sum _ _ ih₀ ih₁ =>
    intro v hc; cases v with
    | left _ _ =>
      simp only [Ty.containsRegion, Bool.or_eq_false_iff] at hc
      simp [adtShrSlotsAt, ih₀ hc.1]
    | right _ _ =>
      simp only [Ty.containsRegion, Bool.or_eq_false_iff] at hc
      simp [adtShrSlotsAt, ih₁ hc.2]
    | _ => rfl
  | adt s =>
    intro v hc
    dsimp only [Ty.containsRegion] at hc
    simp only [adtShrSlotsAt, hc, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
  | bool | int | unit | rawPtr _ | ref _ _ | refMut _ _ | unsafeCell _ =>
    intro v _; cases v <;> rfl

private theorem llbcMutProjSlotsAt_eq_nil_of_containsRegion_false_out {r : RegionVar} :
    ∀ {τ : Ty} {v : LLBC.Val}, τ.containsRegion r = Bool.false → llbcMutProjSlotsAt r τ v = [] := by
  intro τ
  induction τ with
  | pair _ _ ih₀ ih₁ =>
    intro v hc; cases v with
    | pair _ _ =>
      simp only [Ty.containsRegion, Bool.or_eq_false_iff] at hc
      simp [llbcMutProjSlotsAt, ih₀ hc.1, ih₁ hc.2]
    | _ => rfl
  | sum τ₀ τ₁ =>
    intro v hc
    have hgb : giveBackDataTy? [r] (.sum τ₀ τ₁) = none :=
      giveBackDataTy?_eq_none_of_containsAnyRegion_false
        (by simp [Ty.containsAnyRegion, Ty.containsRegion] at hc ⊢; exact hc)
    simp only [llbcMutProjSlotsAt, hgb, Option.isSome_none, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
  | adt s =>
    intro v hc
    have hgb : giveBackDataTy? [r] (.adt s) = none :=
      giveBackDataTy?_eq_none_of_containsAnyRegion_false
        (by simp [Ty.containsAnyRegion, Ty.containsRegion] at hc ⊢; exact hc)
    simp only [llbcMutProjSlotsAt, hgb, Option.isSome_none, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
  | bool | int | unit | rawPtr _ | ref _ _ | refMut _ _ | unsafeCell _ =>
    intro v _; cases v <;> rfl

private theorem llbcMutProjSlotsAt_eq_nil_of_hasBorrows_false_out {r : RegionVar} :
    ∀ {τ : Ty} {v : LLBC.Val}, τ.hasBorrows = Bool.false → llbcMutProjSlotsAt r τ v = [] := by
  intro τ
  induction τ with
  | pair _ _ ih₀ ih₁ =>
    intro v hb; cases v with
    | pair _ _ =>
      simp only [Ty.hasBorrows, Bool.or_eq_false_iff] at hb
      simp [llbcMutProjSlotsAt, ih₀ hb.1, ih₁ hb.2]
    | _ => rfl
  | sum _ _ => intro v hb; simp only [llbcMutProjSlotsAt, hb, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  | adt s =>
    intro v hb
    dsimp only [Ty.hasBorrows] at hb
    simp only [llbcMutProjSlotsAt, hb, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  | bool | int | unit | rawPtr _ | ref _ _ | refMut _ _ | unsafeCell _ =>
    intro v _; cases v <;> rfl

private theorem adtShrSlotsAt_eq_nil_of_hasBorrows_false_out {r : RegionVar} :
    ∀ {τ : Ty} {v : LLBC.Val}, τ.hasBorrows = Bool.false → adtShrSlotsAt r τ v = [] := by
  intro τ
  induction τ with
  | pair _ _ ih₀ ih₁ =>
    intro v hb; cases v with
    | pair _ _ =>
      simp only [Ty.hasBorrows, Bool.or_eq_false_iff] at hb
      simp [adtShrSlotsAt, ih₀ hb.1, ih₁ hb.2]
    | _ => rfl
  | sum _ _ ih₀ ih₁ =>
    intro v hb; cases v with
    | left _ _ =>
      simp only [Ty.hasBorrows, Bool.or_eq_false_iff] at hb
      simp [adtShrSlotsAt, ih₀ hb.1]
    | right _ _ =>
      simp only [Ty.hasBorrows, Bool.or_eq_false_iff] at hb
      simp [adtShrSlotsAt, ih₁ hb.2]
    | _ => rfl
  | adt s =>
    intro v hb
    dsimp only [Ty.hasBorrows] at hb
    simp only [adtShrSlotsAt, hb, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  | bool | int | unit | rawPtr _ | ref _ _ | refMut _ _ | unsafeCell _ =>
    intro v _; cases v <;> rfl

private theorem llbcLoansAt_eq_nil_of_hasBorrows_false_out {r : RegionVar} :
    ∀ {τ : Ty} {v : LLBC.Val}, τ.hasBorrows = Bool.false → llbcLoansAt r τ v = [] := by
  intro τ
  induction τ with
  | pair _ _ ih₀ ih₁ =>
    intro v hb; cases v with
    | pair _ _ =>
      simp only [Ty.hasBorrows, Bool.or_eq_false_iff] at hb
      simp [llbcLoansAt, ih₀ hb.1, ih₁ hb.2]
    | _ => rfl
  | refMut _ _ => intro v hb; simp [Ty.hasBorrows] at hb
  | bool | int | unit | rawPtr _ | ref _ _ | sum _ _ | adt _ | unsafeCell _ =>
    intro v _; cases v <;> rfl

private theorem shrTokAt_eq_nil_of_containsRegion_false_dag {r : RegionVar} {τ : Ty} {v_llbc : LLBC.Val}
    {hv : DataVal} {xs : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val)}
    (htm : TyMatchesLLBCDag τ v_llbc hv)
    (hsm : ShrTokMatch xs (llbcShrLeavesDag τ v_llbc hv))
    (hc : τ.containsRegion r = Bool.false) :
    shrTokAt r xs = [] := by
  have hnil : xs.filter (fun x => x.1 == r) = [] := by
    rw [List.filter_eq_nil_iff]
    intro x hx
    simp only [beq_iff_eq]
    intro heq; subst heq
    have := shrTokMatch_regions_subset_of_tyMatchesLLBCDag τ v_llbc hv xs htm hsm x hx
    rw [hc] at this; cases this
  simp [shrTokAt, hnil]

private theorem concreteProjShr_pair_join_dag {γt : LLBC.ThreadId} {r : RegionVar}
    {a₀ a₁ b₀ b₁ : List (Ty × LLBC.Val)} :
    concreteProjShr (GF := GF) γt r a₀ ∗ concreteProjShr γt r b₀ ∗
      concreteProjShr γt r a₁ ∗ concreteProjShr γt r b₁ ⊢
      concreteProjShr γt r ((a₀ ++ a₁) ++ (b₀ ++ b₁)) := by
  iintro ⟨Ha₀, Hb₀, Ha₁, Hb₁⟩
  iapply (concreteProjShr_append (GF := GF) (γt := γt) (r := r) (a₀ ++ a₁) (b₀ ++ b₁)).mpr
  isplitl [Ha₀ Ha₁]
  · iapply (concreteProjShr_append _ _).mpr; iframe Ha₀ Ha₁
  · iapply (concreteProjShr_append _ _).mpr; iframe Hb₀ Hb₁

private theorem llbcMutProjSlotsAt_nil_or_dag_nil_pair_left {r : RegionVar} {τ₀ τ₁ : Ty}
    {v₀ v₁ : LLBC.Val}
    (h : llbcMutProjSlotsAt r (.pair τ₀ τ₁) (.pair v₀ v₁) = [] ∨
      llbcDagRetMutProjSlotsAt r (.pair τ₀ τ₁) (.pair v₀ v₁) = []) :
    llbcMutProjSlotsAt r τ₀ v₀ = [] ∨ llbcDagRetMutProjSlotsAt r τ₀ v₀ = [] := by
  dsimp only [llbcMutProjSlotsAt, llbcDagRetMutProjSlotsAt, llbcDagParamMutSlotsAt] at h
  rcases h with hl | hr
  · exact .inl (List.append_eq_nil_iff.mp hl).1
  · exact .inr (List.append_eq_nil_iff.mp hr).1

private theorem llbcMutProjSlotsAt_nil_or_dag_nil_pair_right {r : RegionVar} {τ₀ τ₁ : Ty}
    {v₀ v₁ : LLBC.Val}
    (h : llbcMutProjSlotsAt r (.pair τ₀ τ₁) (.pair v₀ v₁) = [] ∨
      llbcDagRetMutProjSlotsAt r (.pair τ₀ τ₁) (.pair v₀ v₁) = []) :
    llbcMutProjSlotsAt r τ₁ v₁ = [] ∨ llbcDagRetMutProjSlotsAt r τ₁ v₁ = [] := by
  dsimp only [llbcMutProjSlotsAt, llbcDagRetMutProjSlotsAt, llbcDagParamMutSlotsAt] at h
  rcases h with hl | hr
  · exact .inl (List.append_eq_nil_iff.mp hl).2
  · exact .inr (List.append_eq_nil_iff.mp hr).2

private theorem canUnfoldShared_valAllSymBs_nil {Ω : State} :
    ∀ {τ : Ty} {v_out : Val} {A_out : RegionVar → List Val × List AbsProj} {P_out : RegionVar → List AbsProj},
      ProjOutputDag Ω τ v_out A_out P_out → τ.canUnfoldShared = Bool.true → valAllSymBs v_out = []
  | _, _, _, _, .symbolic _ _, _ => rfl
  | _, _, _, _, .pair h₀ h₁ _, hc => by
    simp only [Ty.canUnfoldShared, Bool.and_eq_true] at hc
    simp [valAllSymBs, canUnfoldShared_valAllSymBs_nil h₀ hc.1, canUnfoldShared_valAllSymBs_nil h₁ hc.2]
  | _, _, _, _, .shared _ _ _ _ _, _ => rfl
  | _, _, _, _, .sharedUnfold _ _ _ _ _, _ => rfl
  | _, _, _, _, .mut _ _ _, hc => by simp [Ty.canUnfoldShared] at hc
  | _, _, _, _, .refMutNested _ _ _ _ _ _, hc => by simp [Ty.canUnfoldShared] at hc
  | τ₀, _, _, _, .symProj _ _ _ hhead _, hc => by
    cases τ₀ <;> simp [Ty.isSymProjHeadDag] at hhead <;> simp [Ty.canUnfoldShared] at hc

private theorem canUnfoldShared_activeLoanMutTys_nil {Ω : State} :
    ∀ {τ : Ty} {v_out : Val} {A_out : RegionVar → List Val × List AbsProj} {P_out : RegionVar → List AbsProj},
      ProjOutputDag Ω τ v_out A_out P_out → τ.canUnfoldShared = Bool.true → activeLoanMutTys v_out = []
  | _, _, _, _, .symbolic _ _, _ => rfl
  | _, _, _, _, .pair h₀ h₁ _, hc => by
    simp only [Ty.canUnfoldShared, Bool.and_eq_true] at hc
    simp [activeLoanMutTys, canUnfoldShared_activeLoanMutTys_nil h₀ hc.1,
      canUnfoldShared_activeLoanMutTys_nil h₁ hc.2]
  | _, _, _, _, .shared _ _ _ _ _, _ => rfl
  | _, _, _, _, .sharedUnfold _ _ _ _ _, _ => rfl
  | _, _, _, _, .mut _ _ _, hc => by simp [Ty.canUnfoldShared] at hc
  | _, _, _, _, .refMutNested _ _ _ _ _ _, hc => by simp [Ty.canUnfoldShared] at hc
  | τ₀, _, _, _, .symProj _ _ _ hhead _, hc => by
    cases τ₀ <;> simp [Ty.isSymProjHeadDag] at hhead <;> simp [Ty.canUnfoldShared] at hc

private theorem RetOutBundleDag.of_symbolic {τ : Ty} {σ : SymId} {v_llbc : LLBC.Val} {hv : DataVal}
    {shrRets : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val)}
    (hnb : τ.hasBorrows = Bool.false) (htm : TyMatchesLLBCDag τ v_llbc hv)
    (hsm : ShrTokMatch shrRets (llbcShrLeavesDag τ v_llbc hv)) :
    RetOutBundleDag τ (.sym σ τ) (fun _ => ([], [])) (fun _ => []) v_llbc hv shrRets
      [] [] [⟨σ, τ, hv, (htm.inv_plain hnb).valHasType⟩] [] := by
  have hown := htm.inv_plain hnb
  have hflat := hasBorrows_false_imp_flatMut_dagOut hnb
  rw [llbcShrLeavesDag_eq_llbcShrLeaves, llbcShrLeaves_eq_nil_of_hasBorrows_false hnb, ShrTokMatch.nil_iff] at hsm
  subst hsm
  refine ⟨fun r => llbcLoansAt_eq_nil_of_hasBorrows_false_out hnb, fun _ => rfl, fun _ => rfl,
    fun r => llbcDagPendingBorrowsAt_eq_nil_of_flatMut_out hflat,
    fun _ _ => by simp, .nil, .nil, .nil, (by nofun), by simp, .nil, (by nofun), (by nofun),
    fun _ _ => by simp,
    fun r => by simp [llbcMutProjSlotsAt_eq_nil_of_hasBorrows_false_out hnb,
      llbcDagRetMutProjSlotsAt_eq_nil_of_flatMut_out hflat],
    .nil, (by nofun), (by nofun),
    (fun hunf => .sym hnb hunf (.head _) hown hown.sizeof_eq),
    fun s hs => by simp only [List.mem_singleton] at hs; subst hs; exact .inl (by simp [Val.containsSym]),
    (by nofun), ?_, fun fuel As _ _ => by simp [Val.expandShrLoansAux_sym, valAllSymBs]⟩
  intro fuel As ρ _ _
  simp only [Val.expandShrLoansAux_sym, bindValSymsData, DataEnv.lookup?_set]
  refine ⟨fun s hs => ?_, fun b hb => ?_, fun y hy _ => ?_⟩
  · simp only [List.mem_singleton] at hs; subst hs; simp
  · cases hb
  · have hne := hy _ (.head _); simp [hne]

private theorem RetOutBundleDag.of_mut {ρ : RegionVar} {τ : Ty} {σ : SymId} {ℓ_out : Loan}
    {ℓ_pl : LLBC.Loan} {v_in_llbc : LLBC.Val} {hv : DataVal}
    {shrRets : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val)}
    (hnb : τ.hasBorrows = Bool.false) (hown : OwnPlainValTy τ v_in_llbc hv)
    (hsm : ShrTokMatch shrRets (llbcShrLeavesDag (.refMut ρ τ) (.borrowMut ℓ_pl v_in_llbc) hv)) :
    RetOutBundleDag (.refMut ρ τ) (.borrowMut ℓ_out (.sym σ τ))
      (fun ρ' => (if ρ' == ρ then [.loanMut ℓ_out τ] else [], [])) (fun _ => [])
      (.borrowMut ℓ_pl v_in_llbc) hv shrRets
      [⟨ρ, τ, ℓ_out, ℓ_pl, σ, v_in_llbc, hv, .inl hnb⟩] [] [⟨σ, τ, hv, hown.valHasType⟩] [] := by
  have hflat : (Ty.refMut ρ τ).flatMut = Bool.true := by simp [Ty.flatMut, hnb]
  rw [llbcShrLeavesDag_eq_llbcShrLeaves, llbcShrLeaves, Ty.hasRef_eq_false_of_hasBorrows_false hnb] at hsm
  simp only [Bool.false_eq_true, ↓reduceIte, ShrTokMatch.nil_iff] at hsm
  subst hsm
  refine ⟨?_, ?_, ?_, ?_, ?_, .nil, by simp, .nil, (by nofun), by simp, .nil, (by nofun), ?_,
    fun _ _ => by simp, ?_, .nil, (by nofun), (by nofun),
    (fun hc => by simp [Ty.canUnfoldShared] at hc), ?_, (by nofun), ?_,
    fun fuel As _ _ => by simp [Val.expandShrLoansAux_borrowMut, Val.expandShrLoansAux_sym, valAllSymBs]⟩
  · intro r; dsimp only [llbcLoansAt]
    by_cases hr : ρ == r <;> simp [hr]
  · intro r; by_cases hr : r = ρ
    · subst hr; simp [activeLoanMutTys]
    · have h1 : (r == ρ) = Bool.false := beq_false_of_ne hr
      have h2 : (ρ == r) = Bool.false := beq_false_of_ne (Ne.symm hr)
      simp [h1, h2]
  · intro r; simp [isNestedMutSlot, hnb]
  · intro r; simp [llbcDagPendingBorrowsAt_eq_nil_of_flatMut_out hflat, isNestedMutSlot, hnb]
  · intro r w
    by_cases hr : r = ρ
    · subst hr; simp [eq_comm]
    · have h1 : (r == ρ) = Bool.false := beq_false_of_ne hr
      simp only [h1, List.not_mem_nil, List.mem_singleton]
      constructor
      · intro hw; cases hw
      · rintro (⟨_, hf, _⟩ | ⟨_, hm, hρ, _⟩); · cases hf
        · subst hm; exact absurd hρ.symm hr
  · intro m hm hm_bor; simp only [List.mem_singleton] at hm; subst hm
    simp [hnb] at hm_bor
  · intro r
    simp [llbcMutProjSlotsAt, llbcDagRetMutProjSlotsAt_eq_nil_of_flatMut_out hflat]
  · intro s hs; simp only [List.mem_singleton] at hs; subst hs
    exact .inl (by simp [Val.containsSym])
  · intro fuel As ρ_env _ _
    simp only [Val.expandShrLoansAux_borrowMut, Val.expandShrLoansAux_sym, bindValSymsData, DataEnv.lookup?_set]
    refine ⟨fun s hs => ?_, fun b hb => ?_, fun y hy _ => ?_⟩
    · simp only [List.mem_singleton] at hs; subst hs; simp
    · cases hb
    · have hne := hy _ (.head _); simp [hne]

private theorem RetOutBundleDag.of_refMutNested {ρ' : RegionVar} {τ_in : Ty} {ℓ_out : Loan} {σ : SymId}
    {ℓ_pl : LLBC.Loan} {v_in_llbc : LLBC.Val} {hv : DataVal}
    {shrRets : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val)}
    (hbor : τ_in.hasBorrows = Bool.true) (hshape : τ_in.nestedMutShapeOk = Bool.true)
    (hnoSelf : τ_in.containsRegion ρ' = Bool.false) (hnoRefInRef : τ_in.noRefInRef = Bool.true)
    (hsym : SymTyMatchesOwn τ_in v_in_llbc hv)
    (hsm_in : ShrTokMatch shrRets (llbcShrLeavesDag τ_in v_in_llbc hv)) :
    let shrOrig := shrRets.map fun x => (x.2.1, x.2.2.1, x.2.2.2)
    let m : RetMutLeafDag := ⟨ρ', τ_in, ℓ_out, ℓ_pl, σ, v_in_llbc, hv, .inr ⟨hbor, hshape, hnoRefInRef, hnoSelf⟩⟩
    let b : RetSymBLeafDag := ⟨σ, τ_in, hv, .owned v_in_llbc shrOrig, shrRets, Bool.true, hshape, hnoRefInRef,
      hbor, shrTokMatch_regions_subset_of_tyMatchesLLBCDag τ_in v_in_llbc hv shrRets
        (TyMatchesLLBCDag.of_symTyMatchesOwn hsym hshape) hsm_in,
      ⟨hsym, hsm_in.to_symShrTokMatch_of_nestedMutShapeOk hshape, hsm_in, rfl, hsym.sizeof_eq, rfl⟩⟩
    RetOutBundleDag (.refMut ρ' τ_in) (.borrowMut ℓ_out (.symB σ τ_in))
      (fun ρ => (if ρ == ρ' then [.loanMut ℓ_out τ_in] else [],
                 if τ_in.containsRegion ρ then [.projLoans σ τ_in [ρ]] else []))
      (fun ρ => if τ_in.containsRegion ρ then [.pendingProjBorrows ℓ_out τ_in [ρ]] else [])
      (.borrowMut ℓ_pl v_in_llbc) hv shrRets [m] [] [] [b] := by
  intro shrOrig m b
  refine ⟨?_, ?_, ?_, ?_, ?_, by simp [b], by simp, .nil, (by nofun), .nil, by simp, (by nofun),
    ?_, ?_, ?_, by simp [valAllSymBs, b], (by nofun), (by nofun),
    (fun hc => by simp [Ty.canUnfoldShared] at hc), (by nofun), ?_, ?_, ?_⟩
  · intro r; dsimp only [llbcLoansAt]
    by_cases hr : ρ' == r <;> simp [hr, m]
  · intro r; by_cases hr : r = ρ'
    · subst hr; simp [activeLoanMutTys, m]
    · have h1 : (r == ρ') = Bool.false := beq_false_of_ne hr
      have h2 : (ρ' == r) = Bool.false := beq_false_of_ne (Ne.symm hr)
      simp [m, h1, h2]
  · intro r; by_cases hcr : τ_in.containsRegion r <;> simp [isNestedMutSlot, hbor, hshape, hcr, m]
  · intro r; dsimp only [llbcDagPendingBorrowsAt, llbcDagPendingLoansAt]
    by_cases hcr : τ_in.containsRegion r
    · have hne : (ρ' != r) = Bool.true := bne_iff_ne.mpr fun h => by subst h; rw [hnoSelf] at hcr; cases hcr
      simp [hne, hbor, hshape, hcr, isNestedMutSlot, m]
    · simp [hcr, isNestedMutSlot, hbor, hshape, m]
  · intro r w; by_cases hr : r = ρ'
    · subst hr; simp [m, eq_comm]
    · have h1 : (r == ρ') = Bool.false := beq_false_of_ne hr
      simp only [h1, List.not_mem_nil, List.mem_singleton]
      constructor
      · intro hw; cases hw
      · rintro (⟨_, hf, _⟩ | ⟨m', hm', hρ, _⟩); · cases hf
        · subst hm'; exact absurd hρ.symm hr
  · intro m' hm' _
    simp only [List.mem_singleton] at hm'; subst hm'
    exact ⟨b, List.mem_singleton.mpr rfl, rfl, rfl, rfl, rfl, shrOrig, rfl⟩
  · intro r p; by_cases hcr : τ_in.containsRegion r
    · simp only [hcr, ↓reduceIte, List.mem_singleton]
      constructor <;> intro h
      · exact ⟨b, rfl, rfl, hcr, h⟩
      · obtain ⟨b', rfl, _, _, hp⟩ := h; exact hp
    · simp [hcr, b]
  · intro r
    have hdm : llbcMutProjSlotsAt r (.refMut ρ' τ_in) (.borrowMut ℓ_pl v_in_llbc) = [] := rfl
    rw [hdm, List.nil_append]
    dsimp only [llbcDagRetMutProjSlotsAt, llbcDagParamMutSlotsAt]
    by_cases hcr : τ_in.containsRegion r
    · have hne : (ρ' != r) = Bool.true := bne_iff_ne.mpr fun h => by subst h; rw [hnoSelf] at hcr; cases hcr
      simp only [hcr, ↓reduceIte, hne, hbor, hshape, Bool.and_self, List.filterMap_cons,
        AbsProj.projLoansSlotData?]
      cases hgb : giveBackDataTy? [r] τ_in <;> simp [giveBackDataTyDag?, hgb]
    · have hcf : τ_in.containsRegion r = Bool.false := Bool.eq_false_iff.mpr hcr
      simp [hcf]
  · intro b' hb'; simp only [List.mem_singleton] at hb'; subst hb'
    exact .inl (by simp [Val.containsSym, b])
  · intro fuel As ρ_env _ _
    simp only [Val.expandShrLoansAux_borrowMut, Val.expandShrLoansAux_symB, bindValSymsData, DataEnv.lookup?_set]
    refine ⟨(by nofun), fun b' hb' => ?_, fun y _ hyb => ?_⟩
    · simp only [List.mem_singleton] at hb'; subst hb'; simp [b]
    · have hne := hyb b (.head _); simp [b] at hne; simp [hne]
  · intro fuel As _ _
    simp [Val.expandShrLoansAux_borrowMut, Val.expandShrLoansAux_symB, valAllSymBs, b]

private theorem RetOutBundleDag.of_symProj {τ : Ty} {σ : SymId} {v_llbc : LLBC.Val} {hv : DataVal}
    {shrRets : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val)}
    (hbor : τ.hasBorrows = Bool.true) (hflat : τ.flatMut = Bool.true)
    (hhead : τ.isSymProjHeadDag = Bool.true) (hnoRefInRef : τ.noRefInRef = Bool.true)
    (htm : TyMatchesLLBCDag τ v_llbc hv)
    (hsm : ShrTokMatch shrRets (llbcShrLeavesDag τ v_llbc hv)) :
    let hshape := Ty.flatMut_imp_nestedMutShapeOk hflat
    let hsym := htm.to_symTyMatchesOwn_of_shrTokMatch hshape hsm
    let shrOrig := shrRets.map fun x => (x.2.1, x.2.2.1, x.2.2.2)
    let b : RetSymBLeafDag := ⟨σ, τ, hv, .owned v_llbc shrOrig, shrRets, Bool.true, hshape, hnoRefInRef,
      hbor, shrTokMatch_regions_subset_of_tyMatchesLLBCDag τ v_llbc hv shrRets htm hsm,
      ⟨hsym, hsm.to_symShrTokMatch_of_nestedMutShapeOk hshape, hsm, rfl, hsym.sizeof_eq, rfl⟩⟩
    RetOutBundleDag τ (.symB σ τ)
      (fun ρ => if τ.containsRegion ρ then ([], [.projLoans σ τ [ρ]]) else ([], []))
      (fun _ => []) v_llbc hv shrRets [] [] [] [b] := by
  intro hshape hsym shrOrig b
  have hloans : ∀ r, llbcLoansAt r τ v_llbc = [] := fun r => by
    cases τ <;> simp [Ty.isSymProjHeadDag] at hhead <;> rfl
  refine ⟨hloans, ?_, fun _ => rfl, fun r => llbcDagPendingBorrowsAt_eq_nil_of_flatMut_out hflat,
    ?_, by simp [b], .nil, .nil, (by nofun), .nil, by simp, (by nofun), (by nofun), ?_, ?_,
    by simp [valAllSymBs, b], (by nofun), (by nofun), ?_, (by nofun), ?_, ?_, ?_⟩
  · intro r; by_cases τ.containsRegion r <;> simp_all
  · intro r w; by_cases τ.containsRegion r <;> simp_all
  · intro r p; by_cases hcr : τ.containsRegion r
    · simp only [hcr, ↓reduceIte, List.mem_singleton]
      constructor <;> intro h
      · exact ⟨b, rfl, rfl, hcr, h⟩
      · obtain ⟨b', rfl, _, _, hp⟩ := h; exact hp
    · simp [hcr, b]
  · intro r
    rw [llbcDagRetMutProjSlotsAt_eq_nil_of_flatMut_out hflat, List.append_nil]
    by_cases hcr : τ.containsRegion r = Bool.true
    · simp only [hcr, ↓reduceIte, List.filterMap_cons, List.filterMap_nil, AbsProj.projLoansSlotData?]
      cases τ with
      | adt s =>
        dsimp only [Ty.hasBorrows] at hbor
        have hbor' : (¬s.regionArgs = [] ∨ s.typeArgs.hasBorrows = Bool.true) := by
          simpa [LLBC.AdtSpec.hasBorrows_eq] using hbor
        cases hgb : giveBackDataTy? [r] (.adt s)
        · simp [llbcMutProjSlotsAt, hgb]
        · simp [llbcMutProjSlotsAt, hbor', hgb]
      | sum τ₀ τ₁ =>
        cases hgb : giveBackDataTy? [r] (.sum τ₀ τ₁) <;> simp [llbcMutProjSlotsAt, hbor, hgb]
      | _ => simp [Ty.isSymProjHeadDag] at hhead
    · have hcf : τ.containsRegion r = Bool.false := Bool.eq_false_iff.mpr hcr
      simp [hcf, llbcMutProjSlotsAt_eq_nil_of_containsRegion_false_out hcf]
  · intro hc; cases τ <;> simp [Ty.isSymProjHeadDag] at hhead <;> simp [Ty.canUnfoldShared] at hc
  · intro b' hb'; simp only [List.mem_singleton] at hb'; subst hb'
    exact .inl (by simp [Val.containsSym, b])
  · intro fuel As ρ_env _ _; simp only [Val.expandShrLoansAux_symB, bindValSymsData, DataEnv.lookup?_set]
    refine ⟨(by nofun), fun b' hb' => ?_, fun y _ hyb => ?_⟩
    · simp only [List.mem_singleton] at hb'; subst hb'; simp [b]
    · have hne := hyb b (List.mem_singleton.mpr rfl); simp [b] at hne; simp [hne]
  · intro fuel As _ _; simp [Val.expandShrLoansAux_symB, valAllSymBs, b]

private theorem RetOutBundleDag.of_shared {ρ : RegionVar} {τ : Ty} {σ : SymId} {ℓ_out : Loan}
    {ℓ_pl : LLBC.Loan} {q : PosFrac} {u_pl : LLBC.Val} {hv : DataVal}
    (hflat : τ.flatMut = Bool.true) (hnoRefInRef : τ.noRefInRef = Bool.true)
    (hnoTopRef : τ.hasTopRef = Bool.false)
    (hsr : ShrTokMatch [(ρ, ℓ_pl, q, u_pl)] (llbcShrLeavesDag (.ref ρ τ) (.borrowShr ℓ_pl) hv)) :
    let hhr : τ.hasRef = Bool.false := hasTopRef_false_flatMut_imp_hasRef_false hflat hnoTopRef
    let e : RetShrLeafDag := ⟨ρ, τ, ℓ_out, ℓ_pl, q, u_pl, hv, Bool.true, Val.mkSym σ τ, Bool.true, σ,
      fun _ => rfl, fun _ => ⟨hflat, hnoRefInRef, hnoTopRef, by
        rw [llbcShrLeavesDag_eq_llbcShrLeaves, llbcShrLeaves, ShrTokMatch_cons_cons] at hsr
        cases hb : τ.hasBorrows <;> simp only [hb, hhr, Bool.false_eq_true, ↓reduceIte] at hsr
        · exact hsr.2.2.2.1
        · exact hsr.2.2.2.1⟩, fun h => by simp at h⟩
    let syms : List RetSymLeafDag :=
      if hnb : τ.hasBorrows = Bool.false then [⟨σ, τ, hv, by
        rw [llbcShrLeavesDag_eq_llbcShrLeaves, llbcShrLeaves, ShrTokMatch_cons_cons] at hsr
        simp only [hnb, hhr, Bool.false_eq_true, ↓reduceIte] at hsr
        exact shrPlainValTy_valHasType hsr.2.2.1⟩]
      else []
    let symBs : List RetSymBLeafDag :=
      if hbor : τ.hasBorrows = Bool.true then [⟨σ, τ, hv, .shared u_pl [], [], Bool.false,
        Ty.flatMut_imp_nestedMutShapeOk hflat, hnoRefInRef, hbor, (by nofun),
        ⟨hflat, hnoTopRef, rfl, rfl, by
          rw [llbcShrLeavesDag_eq_llbcShrLeaves, llbcShrLeaves, ShrTokMatch_cons_cons] at hsr
          simp only [hbor, ↓reduceIte] at hsr; exact hsr.2.2.1.1,
          by
          rw [llbcShrLeavesDag_eq_llbcShrLeaves, llbcShrLeaves, ShrTokMatch_cons_cons] at hsr
          simp only [hbor, ↓reduceIte] at hsr; exact hsr.2.2.2.1, rfl⟩⟩]
      else []
    RetOutBundleDag (.ref ρ τ) (.borrowShr ℓ_out τ)
      (fun ρ' => (if ρ' == ρ then [.loanShr ℓ_out (Val.mkSym σ τ)] else [], [])) (fun _ => [])
      (.borrowShr ℓ_pl) hv [(ρ, ℓ_pl, q, u_pl)] [] [e] syms symBs := by
  intro hhr e syms symBs
  have hmatch :
      (if τ.hasBorrows = Bool.true then SymTyMatchesShr τ u_pl hv ∧ τ.flatMut = Bool.true
        else ShrPlainValTy τ u_pl hv) ∧
      u_pl.sizeof = τ.sizeof := by
    rw [llbcShrLeavesDag_eq_llbcShrLeaves, llbcShrLeaves, ShrTokMatch_cons_cons] at hsr
    exact ⟨hsr.2.2.1, hsr.2.2.2.1⟩
  have hdisj : ∀ s ∈ syms, ∀ b ∈ symBs, s.σ ≠ b.σ := by
    intro s hs b hb
    cases hbor : τ.hasBorrows
    · simp [symBs, hbor] at hb
    · simp [syms, hbor] at hs
  refine ⟨fun _ => rfl, ?_, fun _ => rfl,
    fun r => llbcDagPendingBorrowsAt_eq_nil_of_flatMut_out (by simpa [Ty.flatMut]),
    ?_, ?_, .nil, by simp, (by nofun), ?_, ?_, hdisj, (by nofun), ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_⟩
  · intro r; by_cases hr : r = ρ
    · subst hr; cases hb : τ.hasBorrows <;> simp [Val.mkSym, hb, activeLoanMutTys]
    · have h1 : (r == ρ) = Bool.false := beq_false_of_ne hr
      simp [h1]
  · intro r w; by_cases hr : r = ρ
    · subst hr
      simp only [beq_self_eq_true, ↓reduceIte, List.mem_singleton, List.not_mem_nil, false_and, exists_false, or_false]
      constructor
      · intro hw; exact ⟨e, rfl, rfl, hw⟩
      · rintro ⟨e', rfl, _, hw⟩; exact hw
    · have h1 : (r == ρ) = Bool.false := beq_false_of_ne hr
      simp only [h1, Bool.false_eq_true, ↓reduceIte, List.not_mem_nil, List.mem_singleton, false_iff, not_or,
        not_exists, not_and]
      refine ⟨?_, (by nofun)⟩
      intro e' he' hρ _; subst he'; exact absurd hρ.symm hr
  · dsimp only [e, symBs]; by_cases hbor : τ.hasBorrows = Bool.true <;> simp [hbor, List.Perm.refl]
  · cases hb : τ.hasBorrows <;> simp [syms, hb]
  · cases hb : τ.hasBorrows <;> simp [symBs, hb]
  · intro r p; simp only [List.not_mem_nil, false_iff, not_exists, not_and]
    intro b hb hown _ _; cases hbor : τ.hasBorrows
    · simp [symBs, hbor] at hb
    · simp [symBs, hbor] at hb; subst hb; simp at hown
  · intro r
    simp [llbcMutProjSlotsAt, llbcDagRetMutProjSlotsAt, llbcDagParamMutSlotsAt]
  · cases hb : τ.hasBorrows <;> simp [symBs, hb, valAllSymBs]
  · intro e' he' _; simp only [List.mem_singleton] at he'; subst he'
    refine ⟨fun hnb => ?_, fun hbor => ?_⟩
    · have hnb' : τ.hasBorrows = Bool.false := hnb
      have hsp : ShrPlainValTy τ u_pl hv := by
        have hm1 := hmatch.1
        simp only [hnb', Bool.false_eq_true, ↓reduceIte] at hm1
        exact hm1
      exact ⟨hsp, ⟨⟨σ, τ, hv, shrPlainValTy_valHasType hsp⟩, by simp [syms, hnb'], rfl, rfl, rfl⟩⟩
    · have hbor' : τ.hasBorrows = Bool.true := hbor
      have hst : SymTyMatchesShr τ u_pl hv := by
        have hm1 := hmatch.1
        simp only [hbor', ↓reduceIte] at hm1
        exact hm1.1
      exact ⟨hst, ⟨⟨σ, τ, hv, .shared u_pl [], [], Bool.false,
        Ty.flatMut_imp_nestedMutShapeOk hflat, hnoRefInRef, hbor', (by nofun),
        ⟨hflat, hnoTopRef, rfl, rfl, hst, hmatch.2, rfl⟩⟩, by simp [symBs, hbor'], rfl, rfl, rfl, rfl, rfl⟩⟩
  · intro e' he' hnf
    simp only [List.mem_singleton] at he'; subst he'
    simp [e] at hnf
  · intro hc
    dsimp only [Ty.canUnfoldShared] at hc
    have hnb : τ.hasBorrows = Bool.false := by
      cases hb : τ.hasBorrows
      · rfl
      · exfalso
        have htop_t := Ty.canUnfoldShared_hasBorrows_eq_hasTopRef hc
        rw [hnoTopRef] at htop_t; rw [hb] at htop_t; cases htop_t
    exact .borrowShr (List.mem_singleton.mpr rfl)
  · intro s hs; cases hb : τ.hasBorrows
    · simp [syms, hb] at hs; subst hs
      exact .inr ⟨ρ, .inl ⟨.loanShr ℓ_out (Val.mkSym σ τ), by simp, by simp [Val.mkSym, hb, Val.containsSym]⟩⟩
    · simp [syms, hb] at hs
  · intro b hb; cases hbor : τ.hasBorrows
    · simp [symBs, hbor] at hb
    · simp [symBs, hbor] at hb; subst hb
      exact .inr ⟨ρ, .inl ⟨.loanShr ℓ_out (Val.mkSym σ τ), by simp, by simp [Val.mkSym, hbor, Val.containsSym]⟩⟩
  · intro fuel As ρ_env hlen hexp
    cases fuel with
    | zero => simp at hlen
    | succ k =>
      have hf := hexp e (.head _)
      dsimp only [e] at hf
      have hexp_eq : (Val.borrowShr ℓ_out τ).expandShrLoansAux As (k + 1) = Val.mkSym σ τ := by
        dsimp only [Val.expandShrLoansAux, Val.expandShrLoansStep]
        rw [hf]; dsimp only
        cases hb : τ.hasBorrows <;> simp [Val.mkSym, hb]
      rw [hexp_eq]
      cases hb : τ.hasBorrows
      · simp [syms, symBs, hb, Val.mkSym, bindValSymsData, DataEnv.lookup?_set]
        intro y hne; simp [hne]
      · simp [syms, symBs, hb, Val.mkSym, bindValSymsData, DataEnv.lookup?_set]
        intro y hne; simp [hne]
  · intro fuel As hlen hexp
    cases fuel with
    | zero => simp at hlen
    | succ k =>
      have hf := hexp e (.head _)
      dsimp only [e] at hf
      have hexp_eq : (Val.borrowShr ℓ_out τ).expandShrLoansAux As (k + 1) = Val.mkSym σ τ := by
        dsimp only [Val.expandShrLoansAux, Val.expandShrLoansStep]
        rw [hf]; dsimp only
        cases hb : τ.hasBorrows <;> simp [Val.mkSym, hb]
      rw [hexp_eq]
      cases hb : τ.hasBorrows <;> simp [symBs, hb, Val.mkSym, valAllSymBs]

private theorem RetOutBundleDag.of_sharedUnfold {Ω : State} {ρ : RegionVar} {τ : Ty} {ℓ_out : Loan}
    {v_in : Val} {A_in : RegionVar → List Val × List AbsProj} {P_in : RegionVar → List AbsProj}
    {ℓ_pl : LLBC.Loan} {q : PosFrac} {u_pl : LLBC.Val} {hv : DataVal}
    {xs_sub : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val)}
    {muts_in : List RetMutLeafDag} {shrs_in : List RetShrLeafDag}
    {syms_in : List RetSymLeafDag} {symBs_in : List RetSymBLeafDag}
    (hbor : τ.hasBorrows = Bool.true) (hunf : τ.canUnfoldShared = Bool.true)
    (hout_in : ProjOutputDag Ω τ v_in A_in P_in)
    (hdisjLoan : v_in.containsLoan ℓ_out = Bool.false ∧ ¬ AbsMapDag.containsLoan A_in ℓ_out ∧
      ¬ PipeProjMapDag.containsLoan P_in ℓ_out)
    (htm_in : TyMatchesLLBCDag τ u_pl hv) (hsz : u_pl.sizeof = τ.sizeof)
    (hb_in : RetOutBundleDag τ v_in A_in P_in u_pl hv xs_sub muts_in shrs_in syms_in symBs_in) :
    let e_top : RetShrLeafDag := ⟨ρ, τ, ℓ_out, ℓ_pl, q, u_pl, hv, Bool.true, v_in, Bool.false, 0,
      fun h => by simp at h, fun h => by simp at h, fun _ => ⟨hbor, hunf, hsz⟩⟩
    let shrs := e_top :: shrs_in.map fun e => { e with isInRet := Bool.false }
    RetOutBundleDag (.ref ρ τ) (.borrowShr ℓ_out τ)
      (fun ρ' => ((if ρ' == ρ then [.loanShr ℓ_out v_in] else []) ++ (A_in ρ').1, (A_in ρ').2))
      P_in (.borrowShr ℓ_pl) hv ((ρ, ℓ_pl, q, u_pl) :: xs_sub) [] shrs syms_in symBs_in := by
  intro e_top shrs
  have hmuts_nil : muts_in = [] := by
    cases muts_in with
    | nil => rfl
    | cons m tail =>
      have hmem : (m.ℓ_pl, m.τ) ∈ ((m :: tail).filter (fun m' => m'.ρ == m.ρ)).map (fun m' => (m'.ℓ_pl, m'.τ)) :=
        List.mem_map_of_mem (List.mem_filter.mpr ⟨.head _, beq_self_eq_true m.ρ⟩)
      rw [← hb_in.mut_llbc m.ρ, llbcLoansAt_eq_nil_of_canUnfoldShared_out hunf] at hmem
      cases hmem
  subst hmuts_nil
  have hflat : τ.flatMut = Bool.true := Ty.canUnfoldShared_flatMut hunf
  have hshrs_not : ℓ_out ∉ shrs_in.map RetShrLeafDag.ℓ_out := by
    intro hmem
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hmem
    have hmemA := (hb_in.mut_in e.ρ (.loanShr e.ℓ_out e.v_in)).mpr (.inl ⟨e, he, rfl, rfl⟩)
    exact hdisjLoan.2.1 ⟨e.ρ, .inl ⟨_, hmemA, by simp [Val.containsLoan]⟩⟩
  have hshrs_nd : (shrs.map RetShrLeafDag.ℓ_out).Nodup := by
    dsimp only [shrs]; rw [List.map_cons, List.map_map]
    have hmap_eq : (shrs_in.map (RetShrLeafDag.ℓ_out ∘ fun e => { e with isInRet := Bool.false })) =
        shrs_in.map RetShrLeafDag.ℓ_out := rfl
    rw [List.nodup_cons, hmap_eq]
    exact ⟨hshrs_not, hb_in.shrs_nodup⟩
  have hmono_sh : ∀ x ∈ shrs_in.map (fun e => (e.ℓ_out, e.ℓ_pl, e.hv, e.τ)),
      x ∈ shrs.map (fun e => (e.ℓ_out, e.ℓ_pl, e.hv, e.τ)) := by
    intro x hx; obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
    exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨{ e with isInRet := Bool.false }, List.mem_map_of_mem he, rfl⟩)
  refine ⟨fun _ => rfl, ?_, fun r => by simpa using hb_in.pipe_projs_eq r,
    fun r => llbcDagPendingBorrowsAt_eq_nil_of_flatMut_out (by simpa [Ty.flatMut]),
    ?_, ?_, .nil, hshrs_nd, (by nofun), hb_in.syms_nodup, hb_in.symBs_nodup, hb_in.disj_sym_symB,
    (by nofun), hb_in.symB_projs_mem, ?_, ?_, ?_, ?_,
    (fun _ => .borrowShr (List.mem_cons_self)), ?_, ?_, ?_, ?_⟩
  · intro r; have hnil := canUnfoldShared_activeLoanMutTys_nil hout_in hunf
    by_cases hr : r = ρ
    · subst hr; simp [activeLoanMutTys, hnil, hb_in.mut_A]
    · have h1 : (r == ρ) = Bool.false := beq_false_of_ne hr
      simp [h1, hb_in.mut_A]
  · intro r w
    simp only [List.mem_append]
    constructor
    · rintro (hhead | htail)
      · by_cases hr : r = ρ
        · subst hr; simp only [beq_self_eq_true, ↓reduceIte, List.mem_singleton] at hhead
          exact .inl ⟨e_top, .head _, rfl, hhead⟩
        · have h1 : (r == ρ) = Bool.false := beq_false_of_ne hr
          simp [h1] at hhead
      · obtain ⟨e, he, rfl, hw⟩ | ⟨m, hm, _⟩ := (hb_in.mut_in r w).mp htail
        · exact .inl ⟨{ e with isInRet := Bool.false }, List.mem_cons_of_mem _ (List.mem_map_of_mem he), rfl, hw⟩
        · cases hm
    · rintro (⟨e', he', rfl, rfl⟩ | ⟨m, hm, _⟩)
      · rcases List.mem_cons.mp he' with rfl | htl
        · exact .inl (by simp [e_top])
        · obtain ⟨e, he, rfl⟩ := List.mem_map.mp htl
          exact .inr ((hb_in.mut_in e.ρ _).mpr (.inl ⟨e, he, rfl, rfl⟩))
      · cases hm
  · dsimp only [shrs]; rw [List.map_cons, List.map_map, List.cons_append]
    exact hb_in.shr_perm.cons _
  · intro r
    simp only [llbcMutProjSlotsAt, llbcDagRetMutProjSlotsAt, llbcDagParamMutSlotsAt,
      List.nil_append, List.length_nil]
    have hlen_in := hb_in.projLoans_len r
    rw [llbcMutProjSlotsAt_eq_nil_of_canUnfoldShared_out hunf,
      llbcDagRetMutProjSlotsAt_eq_nil_of_flatMut_out hflat] at hlen_in
    simpa using hlen_in
  · have hnil := canUnfoldShared_valAllSymBs_nil hout_in hunf
    have hp := hb_in.valAllSymBs_perm
    rw [hnil] at hp
    simpa [valAllSymBs] using hp
  · intro e' he' hflat'
    rcases List.mem_cons.mp he' with rfl | htl
    · simp [e_top] at hflat'
    · obtain ⟨e, he, rfl⟩ := List.mem_map.mp htl
      exact hb_in.flat_shr_refs e he hflat'
  · intro e' he' hnf
    rcases List.mem_cons.mp he' with rfl | htl
    · exact ⟨htm_in, (hb_in.unfolded_val hunf).mono (fun _ h => h) hmono_sh⟩
    · obtain ⟨e, he, rfl⟩ := List.mem_map.mp htl
      have huf := hb_in.unf_shr_refs e he hnf
      exact ⟨huf.1, huf.2.mono (fun _ h => h) hmono_sh⟩
  · intro s hs
    rcases hb_in.sym_occurs s hs with hvc | ⟨r, hrc⟩
    · exact .inr ⟨ρ, .inl ⟨.loanShr ℓ_out v_in, by simp, by simp [Val.containsSym, hvc]⟩⟩
    · refine .inr ⟨r, ?_⟩
      rcases hrc with ⟨w, hw, hc⟩ | ⟨p, hp, hc⟩
      · exact .inl ⟨w, List.mem_append_right _ hw, hc⟩
      · exact .inr ⟨p, hp, hc⟩
  · intro b hb
    rcases hb_in.symB_occurs b hb with hvc | ⟨r, hrc⟩
    · exact .inr ⟨ρ, .inl ⟨.loanShr ℓ_out v_in, by simp, by simp [Val.containsSym, hvc]⟩⟩
    · refine .inr ⟨r, ?_⟩
      rcases hrc with ⟨w, hw, hc⟩ | ⟨p, hp, hc⟩
      · exact .inl ⟨w, List.mem_append_right _ hw, hc⟩
      · exact .inr ⟨p, hp, hc⟩
  · intro fuel As ρ_env hlen hexp
    cases fuel with
    | zero => simp at hlen
    | succ k =>
      have hf := hexp e_top (.head _)
      dsimp only [e_top] at hf
      have hexp_eq : (Val.borrowShr ℓ_out τ).expandShrLoansAux As (k + 1) = v_in.expandShrLoansAux As k := by
        dsimp only [Val.expandShrLoansAux, Val.expandShrLoansStep]; rw [hf]
      rw [hexp_eq]
      exact hb_in.bind_syms_aux k As ρ_env (by simp [shrs] at hlen; omega) fun e he =>
        hexp { e with isInRet := Bool.false } (List.mem_cons_of_mem _ (List.mem_map_of_mem he))
  · intro fuel As hlen hexp
    cases fuel with
    | zero => simp at hlen
    | succ k =>
      have hf := hexp e_top (.head _)
      dsimp only [e_top] at hf
      have hexp_eq : (Val.borrowShr ℓ_out τ).expandShrLoansAux As (k + 1) = v_in.expandShrLoansAux As k := by
        dsimp only [Val.expandShrLoansAux, Val.expandShrLoansStep]; rw [hf]
      rw [hexp_eq]
      exact hb_in.valAllSymBs_perm_aux k As (by simp [shrs] at hlen; omega) fun e he =>
        hexp { e with isInRet := Bool.false } (List.mem_cons_of_mem _ (List.mem_map_of_mem he))

private theorem RetOutBundleDag.of_pair {τ₀ τ₁ : Ty} {v₀ v₁ : Val}
    {A₀ A₁ : RegionVar → List Val × List AbsProj} {P₀ P₁ : RegionVar → List AbsProj}
    {v₀_l v₁_l : LLBC.Val} {hv₀ hv₁ : DataVal}
    {xs₀ xs₁ : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val)}
    {m₀ m₁ : List RetMutLeafDag} {sh₀ sh₁ : List RetShrLeafDag}
    {sy₀ sy₁ : List RetSymLeafDag} {sb₀ sb₁ : List RetSymBLeafDag}
    (hdisj : DisjProjOutputDag v₀ A₀ P₀ v₁ A₁ P₁)
    (hb₀ : RetOutBundleDag τ₀ v₀ A₀ P₀ v₀_l hv₀ xs₀ m₀ sh₀ sy₀ sb₀)
    (hb₁ : RetOutBundleDag τ₁ v₁ A₁ P₁ v₁_l hv₁ xs₁ m₁ sh₁ sy₁ sb₁) :
    RetOutBundleDag (.pair τ₀ τ₁) (.pair v₀ v₁)
      (fun ρ => ((A₀ ρ).1 ++ (A₁ ρ).1, (A₀ ρ).2 ++ (A₁ ρ).2)) (fun ρ => P₀ ρ ++ P₁ ρ)
      (.pair v₀_l v₁_l) (.pair hv₀ hv₁) (xs₀ ++ xs₁)
      (m₀ ++ m₁) (sh₀ ++ sh₁) (sy₀ ++ sy₁) (sb₀ ++ sb₁) := by
  have hm_loan₀ : ∀ m ∈ m₀, AbsMapDag.containsLoan A₀ m.ℓ_out := fun m hm =>
    ⟨m.ρ, .inl ⟨.loanMut m.ℓ_out m.τ, (hb₀.mut_in m.ρ _).mpr (.inr ⟨m, hm, rfl, rfl⟩), by simp [Val.containsLoan]⟩⟩
  have hm_loan₁ : ∀ m ∈ m₁, AbsMapDag.containsLoan A₁ m.ℓ_out := fun m hm =>
    ⟨m.ρ, .inl ⟨.loanMut m.ℓ_out m.τ, (hb₁.mut_in m.ρ _).mpr (.inr ⟨m, hm, rfl, rfl⟩), by simp [Val.containsLoan]⟩⟩
  have hsh_loan₀ : ∀ e ∈ sh₀, AbsMapDag.containsLoan A₀ e.ℓ_out := fun e he =>
    ⟨e.ρ, .inl ⟨.loanShr e.ℓ_out e.v_in, (hb₀.mut_in e.ρ _).mpr (.inl ⟨e, he, rfl, rfl⟩), by simp [Val.containsLoan]⟩⟩
  have hsh_loan₁ : ∀ e ∈ sh₁, AbsMapDag.containsLoan A₁ e.ℓ_out := fun e he =>
    ⟨e.ρ, .inl ⟨.loanShr e.ℓ_out e.v_in, (hb₁.mut_in e.ρ _).mpr (.inl ⟨e, he, rfl, rfl⟩), by simp [Val.containsLoan]⟩⟩
  have hdisj_l : ∀ ℓ, AbsMapDag.containsLoan A₀ ℓ → ¬ AbsMapDag.containsLoan A₁ ℓ :=
    fun ℓ h => (hdisj.2 ℓ (.inr (.inl h))).2.1
  have hdisj_s : ∀ σ, (v₀.containsSym σ = Bool.true ∨ AbsMapDag.containsSym A₀ σ) →
      ¬ (v₁.containsSym σ = Bool.true ∨ AbsMapDag.containsSym A₁ σ) := by
    intro σ h0 h1
    have hd := hdisj.1 σ (h0.elim .inl (fun h => .inr (.inl h)))
    rcases h1 with h1 | h1
    · rw [hd.1] at h1; cases h1
    · exact hd.2.1 h1
  have hsy_disj : ∀ s₀ ∈ sy₀, ∀ s₁ ∈ sy₁, s₀.σ ≠ s₁.σ := fun s₀ hs₀ s₁ hs₁ heq =>
    hdisj_s s₀.σ (hb₀.sym_occurs s₀ hs₀) (heq ▸ hb₁.sym_occurs s₁ hs₁)
  have hsb_disj : ∀ b₀ ∈ sb₀, ∀ b₁ ∈ sb₁, b₀.σ ≠ b₁.σ := fun b₀ hb₀' b₁ hb₁' heq =>
    hdisj_s b₀.σ (hb₀.symB_occurs b₀ hb₀') (heq ▸ hb₁.symB_occurs b₁ hb₁')
  have hsy_sb₀₁ : ∀ s ∈ sy₀, ∀ b ∈ sb₁, s.σ ≠ b.σ := fun s hs b hb' heq =>
    hdisj_s s.σ (hb₀.sym_occurs s hs) (heq ▸ hb₁.symB_occurs b hb')
  have hsy_sb₁₀ : ∀ s ∈ sy₁, ∀ b ∈ sb₀, s.σ ≠ b.σ := fun s hs b hb' heq =>
    hdisj_s b.σ (hb₀.symB_occurs b hb') (heq ▸ hb₁.sym_occurs s hs)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro r; simp [llbcLoansAt, hb₀.mut_llbc, hb₁.mut_llbc, List.filter_append, List.map_append]
  · intro r; simp [hb₀.mut_A, hb₁.mut_A, List.flatMap_append, List.filter_append, List.map_append]
  · intro r; simp [hb₀.pipe_projs_eq, hb₁.pipe_projs_eq, List.filter_append, List.map_append]
  · intro r; simp [llbcDagPendingBorrowsAt, llbcDagPendingLoansAt, hb₀.pipe_llbc_eq, hb₁.pipe_llbc_eq,
      List.filter_append, List.map_append]
  · intro r w
    constructor
    · intro hmem
      rcases List.mem_append.mp hmem with h | h
      · obtain ⟨e, he, rfl, hw⟩ | ⟨m, hm, rfl, hw⟩ := (hb₀.mut_in r w).mp h
        · exact .inl ⟨e, List.mem_append_left _ he, rfl, hw⟩
        · exact .inr ⟨m, List.mem_append_left _ hm, rfl, hw⟩
      · obtain ⟨e, he, rfl, hw⟩ | ⟨m, hm, rfl, hw⟩ := (hb₁.mut_in r w).mp h
        · exact .inl ⟨e, List.mem_append_right _ he, rfl, hw⟩
        · exact .inr ⟨m, List.mem_append_right _ hm, rfl, hw⟩
    · rintro (⟨e, he, rfl, hw⟩ | ⟨m, hm, rfl, hw⟩)
      · rcases List.mem_append.mp he with he₀ | he₁
        · exact List.mem_append_left _ ((hb₀.mut_in e.ρ w).mpr (.inl ⟨e, he₀, rfl, hw⟩))
        · exact List.mem_append_right _ ((hb₁.mut_in e.ρ w).mpr (.inl ⟨e, he₁, rfl, hw⟩))
      · rcases List.mem_append.mp hm with hm₀ | hm₁
        · exact List.mem_append_left _ ((hb₀.mut_in m.ρ w).mpr (.inr ⟨m, hm₀, rfl, hw⟩))
        · exact List.mem_append_right _ ((hb₁.mut_in m.ρ w).mpr (.inr ⟨m, hm₁, rfl, hw⟩))
  · simp only [List.map_append, List.flatMap_append]
    exact (hb₀.shr_perm.append hb₁.shr_perm).trans (by
      simp only [List.append_assoc]
      exact List.Perm.append_left _ (List.perm_append_comm_assoc _ _ _))
  · rw [List.map_append, List.nodup_append]
    refine ⟨hb₀.muts_nodup, hb₁.muts_nodup, fun a ha b hb heq => ?_⟩
    obtain ⟨m0, hm0', rfl⟩ := List.mem_map.mp ha
    obtain ⟨m1, hm1', rfl⟩ := List.mem_map.mp hb
    exact hdisj_l m0.ℓ_out (hm_loan₀ m0 hm0') (heq ▸ hm_loan₁ m1 hm1')
  · rw [List.map_append, List.nodup_append]
    refine ⟨hb₀.shrs_nodup, hb₁.shrs_nodup, fun a ha b hb heq => ?_⟩
    obtain ⟨e0, he0', rfl⟩ := List.mem_map.mp ha
    obtain ⟨e1, he1', rfl⟩ := List.mem_map.mp hb
    exact hdisj_l e0.ℓ_out (hsh_loan₀ e0 he0') (heq ▸ hsh_loan₁ e1 he1')
  · intro m hm e he
    rcases List.mem_append.mp hm with hm₀ | hm₁ <;> rcases List.mem_append.mp he with he₀ | he₁
    · exact hb₀.disj_mut_shr m hm₀ e he₀
    · exact fun heq => hdisj_l m.ℓ_out (hm_loan₀ m hm₀) (heq ▸ hsh_loan₁ e he₁)
    · exact fun heq => hdisj_l e.ℓ_out (hsh_loan₀ e he₀) (heq ▸ hm_loan₁ m hm₁)
    · exact hb₁.disj_mut_shr m hm₁ e he₁
  · rw [List.map_append, List.nodup_append]
    refine ⟨hb₀.syms_nodup, hb₁.syms_nodup, fun a ha b hb heq => ?_⟩
    obtain ⟨s0, hs0', rfl⟩ := List.mem_map.mp ha
    obtain ⟨s1, hs1', rfl⟩ := List.mem_map.mp hb
    exact hsy_disj s0 hs0' s1 hs1' heq
  · rw [List.map_append, List.nodup_append]
    refine ⟨hb₀.symBs_nodup, hb₁.symBs_nodup, fun a ha b hb heq => ?_⟩
    obtain ⟨b0, hb0'', rfl⟩ := List.mem_map.mp ha
    obtain ⟨b1, hb1'', rfl⟩ := List.mem_map.mp hb
    exact hsb_disj b0 hb0'' b1 hb1'' heq
  · intro s hs b hb
    rcases List.mem_append.mp hs with hs₀ | hs₁ <;> rcases List.mem_append.mp hb with hb₀' | hb₁'
    · exact hb₀.disj_sym_symB s hs₀ b hb₀'
    · exact hsy_sb₀₁ s hs₀ b hb₁'
    · exact fun h => hsy_sb₁₀ s hs₁ b hb₀' h
    · exact hb₁.disj_sym_symB s hs₁ b hb₁'
  · intro m hm hbor
    rcases List.mem_append.mp hm with hm₀ | hm₁
    · obtain ⟨b, hb, h⟩ := hb₀.mut_symB m hm₀ hbor
      exact ⟨b, List.mem_append_left _ hb, h⟩
    · obtain ⟨b, hb, h⟩ := hb₁.mut_symB m hm₁ hbor
      exact ⟨b, List.mem_append_right _ hb, h⟩
  · intro r p
    constructor
    · intro hp
      rcases List.mem_append.mp hp with h | h
      · obtain ⟨b, hb, h⟩ := (hb₀.symB_projs_mem r p).mp h; exact ⟨b, List.mem_append_left _ hb, h⟩
      · obtain ⟨b, hb, h⟩ := (hb₁.symB_projs_mem r p).mp h; exact ⟨b, List.mem_append_right _ hb, h⟩
    · rintro ⟨b, hb, h⟩
      rcases List.mem_append.mp hb with h0 | h1
      · exact List.mem_append_left _ ((hb₀.symB_projs_mem r p).mpr ⟨b, h0, h⟩)
      · exact List.mem_append_right _ ((hb₁.symB_projs_mem r p).mpr ⟨b, h1, h⟩)
  · intro r
    simp only [List.filterMap_append, List.length_append, hb₀.projLoans_len r, hb₁.projLoans_len r,
      llbcMutProjSlotsAt, llbcDagRetMutProjSlotsAt, llbcDagParamMutSlotsAt]
    omega
  · simp only [List.filter_append, List.map_append, valAllSymBs]
    exact hb₀.valAllSymBs_perm.append hb₁.valAllSymBs_perm
  · intro e he hfl
    rcases List.mem_append.mp he with he₀ | he₁
    · have hf := hb₀.flat_shr_refs e he₀ hfl
      refine ⟨fun hnb => ?_, fun hbor => ?_⟩
      · obtain ⟨hsp, s, hs, h⟩ := hf.1 hnb; exact ⟨hsp, s, List.mem_append_left _ hs, h⟩
      · obtain ⟨hst, b, hb, h⟩ := hf.2 hbor; exact ⟨hst, b, List.mem_append_left _ hb, h⟩
    · have hf := hb₁.flat_shr_refs e he₁ hfl
      refine ⟨fun hnb => ?_, fun hbor => ?_⟩
      · obtain ⟨hsp, s, hs, h⟩ := hf.1 hnb; exact ⟨hsp, s, List.mem_append_right _ hs, h⟩
      · obtain ⟨hst, b, hb, h⟩ := hf.2 hbor; exact ⟨hst, b, List.mem_append_right _ hb, h⟩
  · intro e he hnf
    rcases List.mem_append.mp he with he₀ | he₁
    · obtain ⟨htm, hun⟩ := hb₀.unf_shr_refs e he₀ hnf
      exact ⟨htm, hun.mono (fun _ h => List.mem_append_left _ h) (fun x hx => by
        obtain ⟨e', he', rfl⟩ := List.mem_map.mp hx
        exact List.mem_map.mpr ⟨e', List.mem_append_left _ he', rfl⟩)⟩
    · obtain ⟨htm, hun⟩ := hb₁.unf_shr_refs e he₁ hnf
      exact ⟨htm, hun.mono (fun _ h => List.mem_append_right _ h) (fun x hx => by
        obtain ⟨e', he', rfl⟩ := List.mem_map.mp hx
        exact List.mem_map.mpr ⟨e', List.mem_append_right _ he', rfl⟩)⟩
  · intro hc; simp only [Ty.canUnfoldShared, Bool.and_eq_true] at hc
    exact .pair
      ((hb₀.unfolded_val hc.1).mono (fun _ h => List.mem_append_left _ h) (fun x hx => by
        obtain ⟨e', he', rfl⟩ := List.mem_map.mp hx
        exact List.mem_map.mpr ⟨e', List.mem_append_left _ he', rfl⟩))
      ((hb₁.unfolded_val hc.2).mono (fun _ h => List.mem_append_right _ h) (fun x hx => by
        obtain ⟨e', he', rfl⟩ := List.mem_map.mp hx
        exact List.mem_map.mpr ⟨e', List.mem_append_right _ he', rfl⟩))
  · intro s hs; rcases List.mem_append.mp hs with hs₀ | hs₁
    · rcases hb₀.sym_occurs s hs₀ with h | ⟨r, h⟩
      · exact .inl (by simp [Val.containsSym, h])
      · refine .inr ⟨r, ?_⟩
        rcases h with ⟨w, hw, hc⟩ | ⟨p, hp, hc⟩
        · exact .inl ⟨w, List.mem_append_left _ hw, hc⟩
        · exact .inr ⟨p, List.mem_append_left _ hp, hc⟩
    · rcases hb₁.sym_occurs s hs₁ with h | ⟨r, h⟩
      · exact .inl (by simp [Val.containsSym, h])
      · refine .inr ⟨r, ?_⟩
        rcases h with ⟨w, hw, hc⟩ | ⟨p, hp, hc⟩
        · exact .inl ⟨w, List.mem_append_right _ hw, hc⟩
        · exact .inr ⟨p, List.mem_append_right _ hp, hc⟩
  · intro b hb; rcases List.mem_append.mp hb with hb₀' | hb₁'
    · rcases hb₀.symB_occurs b hb₀' with h | ⟨r, h⟩
      · exact .inl (by simp [Val.containsSym, h])
      · refine .inr ⟨r, ?_⟩
        rcases h with ⟨w, hw, hc⟩ | ⟨p, hp, hc⟩
        · exact .inl ⟨w, List.mem_append_left _ hw, hc⟩
        · exact .inr ⟨p, List.mem_append_left _ hp, hc⟩
    · rcases hb₁.symB_occurs b hb₁' with h | ⟨r, h⟩
      · exact .inl (by simp [Val.containsSym, h])
      · refine .inr ⟨r, ?_⟩
        rcases h with ⟨w, hw, hc⟩ | ⟨p, hp, hc⟩
        · exact .inl ⟨w, List.mem_append_right _ hw, hc⟩
        · exact .inr ⟨p, List.mem_append_right _ hp, hc⟩
  · intro fuel As ρ_env hlen hexp
    simp only [Val.expandShrLoansAux_pair, bindValSymsData]
    rw [List.length_append] at hlen
    have h0 := hb₀.bind_syms_aux fuel As ρ_env (by omega) fun e he => hexp e (List.mem_append_left _ he)
    have h1 := hb₁.bind_syms_aux fuel As (bindValSymsData (v₀.expandShrLoansAux As fuel) hv₀ ρ_env)
      (by omega) fun e he => hexp e (List.mem_append_right _ he)
    refine ⟨fun s hs => ?_, fun b hb => ?_, fun y hsy hyb => ?_⟩
    · rcases List.mem_append.mp hs with hs₀ | hs₁
      · exact (h1.2.2 (.sym s.σ) (fun s' hs' h => hsy_disj s hs₀ s' hs' (by injection h))
          (fun b' hb' h => hsy_sb₀₁ s hs₀ b' hb' (by injection h))).trans (h0.1 s hs₀)
      · exact h1.1 s hs₁
    · rcases List.mem_append.mp hb with hb₀' | hb₁'
      · exact (h1.2.2 (.sym b.σ) (fun s' hs' h => hsy_sb₁₀ s' hs' b hb₀' (by injection h.symm))
          (fun b' hb' h => hsb_disj b hb₀' b' hb' (by injection h))).trans (h0.2.1 b hb₀')
      · exact h1.2.1 b hb₁'
    · exact (h1.2.2 y (fun s' hs' => hsy s' (List.mem_append_right _ hs'))
        (fun b' hb' => hyb b' (List.mem_append_right _ hb'))).trans
        (h0.2.2 y (fun s' hs' => hsy s' (List.mem_append_left _ hs'))
          (fun b' hb' => hyb b' (List.mem_append_left _ hb')))
  · intro fuel As hlen hexp
    simp only [Val.expandShrLoansAux_pair, valAllSymBs, List.map_append]
    rw [List.length_append] at hlen
    exact (hb₀.valAllSymBs_perm_aux fuel As (by omega) fun e he => hexp e (List.mem_append_left _ he)).append
      (hb₁.valAllSymBs_perm_aux fuel As (by omega) fun e he => hexp e (List.mem_append_right _ he))

private theorem adtShrSlotsAt_eq_nil_of_canUnfoldShared_out {r : RegionVar} :
    ∀ {τ : Ty} {u_pl : LLBC.Val}, τ.canUnfoldShared = Bool.true → adtShrSlotsAt r τ u_pl = []
  | .pair _ _, u, h => by
    simp only [Ty.canUnfoldShared, Bool.and_eq_true] at h
    cases u with
    | pair u₀ u₁ =>
      simp [adtShrSlotsAt, adtShrSlotsAt_eq_nil_of_canUnfoldShared_out h.1,
        adtShrSlotsAt_eq_nil_of_canUnfoldShared_out h.2]
    | _ => rfl
  | .bool, _, _ | .int, _, _ | .unit, _, _ | .ref _ _, _, _ => rfl
  | .rawPtr _, _, h | .unsafeCell _, _, h | .sum _ _, _, h
  | .refMut _ _, _, h | .adt _, _, h => by simp [Ty.canUnfoldShared] at h

theorem RetOutBundleDag.exists_of_projOutputDag {γt : LLBC.ThreadId} {Ω : State}
    {τ : Ty} {v_out : Val} {A_out : RegionVar → List Val × List AbsProj}
    {P_out : RegionVar → List AbsProj} {v_llbc : LLBC.Val} {hv : DataVal}
    {shrRets : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val)}
    (hout : ProjOutputDag Ω τ v_out A_out P_out)
    (htm : TyMatchesLLBCDag τ v_llbc hv)
    (hsm : ShrTokMatch shrRets (llbcShrLeavesDag τ v_llbc hv)) :
    ∃ muts shrs syms symBs,
      RetOutBundleDag τ v_out A_out P_out v_llbc hv shrRets muts shrs syms symBs ∧
      (∀ m ∈ muts, m.ρ ∈ τ.allRegions ∧ Ω.FreshLoan m.ℓ_out) ∧
      (∀ e ∈ shrs, e.ρ ∈ τ.allRegions ∧ Ω.FreshLoan e.ℓ_out) ∧
      (∀ s ∈ syms, Ω.FreshSym s.σ) ∧
      (∀ r S_sym',
        (∀ b ∈ symBs, S_sym' b.σ = some b.real) →
        (llbcMutProjSlotsAt r τ v_llbc = [] ∨ llbcDagRetMutProjSlotsAt r τ v_llbc = []) →
        ∀ hvs : List DataVal,
          hvs.length = (llbcMutProjSlotsAt r τ v_llbc ++ llbcDagRetMutProjSlotsAt r τ v_llbc).length →
          absProjMutInputs (GF := GF) γt S_sym' (A_out r).2 hvs ⊢
            concreteProjMut γt r (llbcMutProjSlotsAt r τ v_llbc ++ llbcDagRetMutProjSlotsAt r τ v_llbc) hvs) ∧
      (∀ r S_sym',
        (∀ b ∈ symBs, S_sym' b.σ = some b.real) →
        absProjShrInputs (GF := GF) γt S_sym' (A_out r).2 ⊢
          rawShrTokBag γt (shrTokAt r (symBs.flatMap RetSymBLeafDag.shrRets)) ∗
            concreteProjShr γt r (adtShrSlotsAt r τ v_llbc ++ llbcDagAdtShrSlotsAt r τ v_llbc)) ∧
      (∀ (L' : Loan → LLBC.Loan) (S' : ShrCtx) (S_sym' : SymCtx) (ρ_abs : DataEnv),
        (∀ m ∈ muts, L' m.ℓ_out = m.ℓ_pl) →
        (∀ e ∈ shrs, L' e.ℓ_out = e.ℓ_pl ∧ S' e.ℓ_out = some (e.u_pl, e.hv)) →
        (∀ s ∈ syms, ρ_abs.lookup? (.sym s.σ) = some s.hv) →
        (∀ b ∈ symBs, S_sym' b.σ = some b.real ∧ (b.isOwned = Bool.true → ρ_abs.lookup? (.sym b.σ) = some b.hv)) →
        rawShrTokBag (GF := GF) γt ((shrs.filter RetShrLeafDag.isInRet).map fun e =>
            (e.ℓ_pl, e.q.half.toShrFrac, e.u_pl)) ⊢
          OwnValFrac (GF := GF) γt L' S' ρ_abs
            (shrFoldNested ((shrs.filter RetShrLeafDag.isInRet).map fun e => (e.ρ, e.ℓ_out, e.q.half, e.u_pl)))
            v_out v_llbc hv S_sym') := by
  induction hout generalizing v_llbc hv shrRets with
  | @symbolic τ σ hnb hfresh =>
    refine ⟨[], [], [⟨σ, τ, hv, (htm.inv_plain hnb).valHasType⟩], [],
      RetOutBundleDag.of_symbolic hnb htm hsm, by nofun, by nofun, ?_, ?_, ?_, ?_⟩
    · intro s hs; simp only [List.mem_singleton] at hs; subst hs; exact hfresh
    · intro r _ _ _ hvs hlen
      rw [llbcMutProjSlotsAt_eq_nil_of_hasBorrows_false_out hnb,
        llbcDagRetMutProjSlotsAt_eq_nil_of_flatMut_out (hasBorrows_false_imp_flatMut_dagOut hnb)] at hlen ⊢
      cases hvs with
      | nil => simp [absProjMutInputs, concreteProjMut]; iintro _; ipureintro; trivial
      | cons _ _ => simp at hlen
    · intro r _ _
      rw [adtShrSlotsAt_eq_nil_of_hasBorrows_false_out hnb,
        llbcDagAdtShrSlotsAt_eq_nil_of_flatMut_out (hasBorrows_false_imp_flatMut_dagOut hnb)]
      simp only [absProjShrInputs, shrTokAt, List.flatMap_nil, List.filter_nil, List.map_nil,
        rawShrTokBag, List.append_nil, concreteProjShr]
      iintro H; isplitl [H]; · iexact H
      · ipureintro; trivial
    · intro _ _ S_sym' ρ_abs _ _ hs _
      simp only [List.filter_nil, List.map_nil, shrFoldNested]
      have hs' := hs _ List.mem_cons_self
      have hplain := htm.inv_plain hnb
      dsimp only [rawShrTokBag, OwnValFrac, OwnValLoanFrac]
      iintro _
      iexists FracMap.empty
      ipureintro
      exact ⟨hs', hplain, hplain.sizeof_eq, rfl, rfl⟩
  | @pair τ₀ τ₁ v₀ v₁ A₀ A₁ P₀ P₁ h₀ h₁ hdisj ih₀ ih₁ =>
    obtain ⟨v₀_l, v₁_l, hv₀, hv₁, rfl, rfl, htm₀, htm₁⟩ := htm.inv_pair
    dsimp only [llbcShrLeavesDag] at hsm
    obtain ⟨xs₀, xs₁, rfl, hsm₀, hsm₁⟩ := hsm.split_append
    obtain ⟨m₀, sh₀, sy₀, sb₀, hb₀, hm₀, he₀, hs₀, hmut₀, hshr₀, hown₀⟩ := ih₀ htm₀ hsm₀
    obtain ⟨m₁, sh₁, sy₁, sb₁, hb₁, hm₁, he₁, hs₁, hmut₁, hshr₁, hown₁⟩ := ih₁ htm₁ hsm₁
    refine ⟨m₀ ++ m₁, sh₀ ++ sh₁, sy₀ ++ sy₁, sb₀ ++ sb₁,
      RetOutBundleDag.of_pair hdisj hb₀ hb₁, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro m hm
      simp only [Ty.allRegions, List.mem_append]
      rcases List.mem_append.mp hm with hm' | hm'
      · exact ⟨.inl (hm₀ m hm').1, (hm₀ m hm').2⟩
      · exact ⟨.inr (hm₁ m hm').1, (hm₁ m hm').2⟩
    · intro e he
      simp only [Ty.allRegions, List.mem_append]
      rcases List.mem_append.mp he with he' | he'
      · exact ⟨.inl (he₀ e he').1, (he₀ e he').2⟩
      · exact ⟨.inr (he₁ e he').1, (he₁ e he').2⟩
    · intro s hs
      rcases List.mem_append.mp hs with hs' | hs'
      · exact hs₀ s hs'
      · exact hs₁ s hs'
    · intro r S_sym' hS hnil hvs hlen
      have hnil₀ := llbcMutProjSlotsAt_nil_or_dag_nil_pair_left hnil
      have hnil₁ := llbcMutProjSlotsAt_nil_or_dag_nil_pair_right hnil
      dsimp only
      have happ_slots :
          llbcMutProjSlotsAt r (τ₀.pair τ₁) (v₀_l.pair v₁_l) ++
            llbcDagRetMutProjSlotsAt r (τ₀.pair τ₁) (v₀_l.pair v₁_l) =
          (llbcMutProjSlotsAt r τ₀ v₀_l ++ llbcDagRetMutProjSlotsAt r τ₀ v₀_l) ++
            (llbcMutProjSlotsAt r τ₁ v₁_l ++ llbcDagRetMutProjSlotsAt r τ₁ v₁_l) := by
        dsimp only [llbcMutProjSlotsAt, llbcDagRetMutProjSlotsAt, llbcDagParamMutSlotsAt] at hnil ⊢
        rcases hnil with hm_nil | hd_nil
        · rw [List.append_eq_nil_iff] at hm_nil
          simp [hm_nil.1, hm_nil.2]
        · rw [List.append_eq_nil_iff] at hd_nil
          simp [hd_nil.1, hd_nil.2]
      rw [happ_slots] at hlen ⊢
      rw [List.length_append] at hlen
      have htake_len :
          (hvs.take (llbcMutProjSlotsAt r τ₀ v₀_l ++ llbcDagRetMutProjSlotsAt r τ₀ v₀_l).length).length =
            (llbcMutProjSlotsAt r τ₀ v₀_l ++ llbcDagRetMutProjSlotsAt r τ₀ v₀_l).length := by
        rw [List.length_take]; omega
      have hdrop_len :
          (hvs.drop (llbcMutProjSlotsAt r τ₀ v₀_l ++ llbcDagRetMutProjSlotsAt r τ₀ v₀_l).length).length =
            (llbcMutProjSlotsAt r τ₁ v₁_l ++ llbcDagRetMutProjSlotsAt r τ₁ v₁_l).length := by
        rw [List.length_drop]; omega
      have hS₀ : ∀ b ∈ sb₀, S_sym' b.σ = some b.real := fun b hb => hS b (List.mem_append_left _ hb)
      have hS₁ : ∀ b ∈ sb₁, S_sym' b.σ = some b.real := fun b hb => hS b (List.mem_append_right _ hb)
      have hm_ent₀ := hmut₀ r S_sym' hS₀ hnil₀ _ htake_len
      have hm_ent₁ := hmut₁ r S_sym' hS₁ hnil₁ _ hdrop_len
      rw [← List.take_append_drop (llbcMutProjSlotsAt r τ₀ v₀_l ++ llbcDagRetMutProjSlotsAt r τ₀ v₀_l).length hvs]
      have hlen_a₀ : (hvs.take (llbcMutProjSlotsAt r τ₀ v₀_l ++ llbcDagRetMutProjSlotsAt r τ₀ v₀_l).length).length =
          ((A₀ r).2.filterMap AbsProj.projLoansSlotData?).length := by
        rw [hb₀.projLoans_len r]; exact htake_len
      refine (absProjMutInputs_append (GF := GF) (γt := γt) (S_sym := S_sym') hlen_a₀).mp.trans ?_
      refine (BI.sep_mono hm_ent₀ hm_ent₁).trans ?_
      rw [List.take_append_drop]
      exact (concreteProjMut_append (GF := GF) (γt := γt) (r := r)
        (llbcMutProjSlotsAt r τ₀ v₀_l ++ llbcDagRetMutProjSlotsAt r τ₀ v₀_l)
        (llbcMutProjSlotsAt r τ₁ v₁_l ++ llbcDagRetMutProjSlotsAt r τ₁ v₁_l) hvs).mpr
    · intro r S_sym' hS
      dsimp only
      have hS₀ : ∀ b ∈ sb₀, S_sym' b.σ = some b.real := fun b hb => hS b (List.mem_append_left _ hb)
      have hS₁ : ∀ b ∈ sb₁, S_sym' b.σ = some b.real := fun b hb => hS b (List.mem_append_right _ hb)
      have hs_ent₀ := hshr₀ r S_sym' hS₀
      have hs_ent₁ := hshr₁ r S_sym' hS₁
      have happ_in := (absProjShrInputs_append (GF := GF) (γt := γt) (S_sym := S_sym') (A₀ r).2 (A₁ r).2).mp
      have htok_app :
          shrTokAt r ((sb₀ ++ sb₁).flatMap RetSymBLeafDag.shrRets) =
            shrTokAt r (sb₀.flatMap RetSymBLeafDag.shrRets) ++
              shrTokAt r (sb₁.flatMap RetSymBLeafDag.shrRets) := by
        simp [shrTokAt, List.flatMap_append]
      rw [htok_app]
      have hraw := (@rawShrTokBag_append hlc GF (by infer_instance) γt
        (shrTokAt r (sb₀.flatMap RetSymBLeafDag.shrRets))
        (shrTokAt r (sb₁.flatMap RetSymBLeafDag.shrRets))).mpr
      dsimp only [adtShrSlotsAt, llbcDagAdtShrSlotsAt]
      have hproj := concreteProjShr_pair_join_dag (GF := GF) (γt := γt) (r := r)
        (a₀ := adtShrSlotsAt r τ₀ v₀_l) (a₁ := adtShrSlotsAt r τ₁ v₁_l)
        (b₀ := llbcDagAdtShrSlotsAt r τ₀ v₀_l) (b₁ := llbcDagAdtShrSlotsAt r τ₁ v₁_l)
      have hsp₀ := (concreteProjShr_append (GF := GF) (γt := γt) (r := r)
        (adtShrSlotsAt r τ₀ v₀_l) (llbcDagAdtShrSlotsAt r τ₀ v₀_l)).mp
      have hsp₁ := (concreteProjShr_append (GF := GF) (γt := γt) (r := r)
        (adtShrSlotsAt r τ₁ v₁_l) (llbcDagAdtShrSlotsAt r τ₁ v₁_l)).mp
      refine happ_in.trans ((BI.sep_mono hs_ent₀ hs_ent₁).trans ?_)
      iintro ⟨⟨Hr₀, Hp₀⟩, ⟨Hr₁, Hp₁⟩⟩
      isplitl [Hr₀ Hr₁]
      · iapply hraw; iframe Hr₀ Hr₁
      · icases hsp₀ $$ Hp₀ with ⟨Hp₀a, Hp₀b⟩
        icases hsp₁ $$ Hp₁ with ⟨Hp₁a, Hp₁b⟩
        iapply hproj; iframe Hp₀a Hp₀b Hp₁a Hp₁b
    · intro L' S' S_sym' ρ_abs hL hE hs hB
      have ho₀ := hown₀ L' S' S_sym' ρ_abs
        (fun m hm => hL m (List.mem_append_left _ hm))
        (fun e he => hE e (List.mem_append_left _ he))
        (fun s hsmem => hs s (List.mem_append_left _ hsmem))
        (fun b hb => hB b (List.mem_append_left _ hb))
      have ho₁ := hown₁ L' S' S_sym' ρ_abs
        (fun m hm => hL m (List.mem_append_right _ hm))
        (fun e he => hE e (List.mem_append_right _ he))
        (fun s hsmem => hs s (List.mem_append_right _ hsmem))
        (fun b hb => hB b (List.mem_append_right _ hb))
      simp only [List.filter_append, List.map_append, shrFoldNested_append]
      have hraw := (@rawShrTokBag_append hlc GF (by infer_instance) γt
        ((sh₀.filter RetShrLeafDag.isInRet).map fun e => (e.ℓ_pl, e.q.half.toShrFrac, e.u_pl))
        ((sh₁.filter RetShrLeafDag.isInRet).map fun e => (e.ℓ_pl, e.q.half.toShrFrac, e.u_pl))).mp
      iintro H
      icases hraw $$ H with ⟨H₀, H₁⟩
      dsimp only [OwnValFrac] at ho₀ ho₁ ⊢
      icases ho₀ $$ H₀ with ⟨%fl₀, Hv₀⟩
      icases ho₁ $$ H₁ with ⟨%fl₁, Hv₁⟩
      dsimp only [OwnValLoanFrac]
      iexists FracMap.add fl₀ fl₁, v₀_l, v₁_l, hv₀, hv₁, _, _, fl₀, fl₁
      isplitl []
      · ipureintro; exact ⟨rfl, rfl, rfl, rfl⟩
      · iframe Hv₀ Hv₁
  | @shared ρ τ σ ℓ hflat hfreshSym hfreshLoan hnoRefInRef hnoTopRef =>
    obtain ⟨ℓ_pl, rfl, hshr_wf⟩ := htm.inv_shr_ref
    have hhr := hasTopRef_false_flatMut_imp_hasRef_false hflat hnoTopRef
    dsimp only [llbcShrLeavesDag] at hsm
    cases shrRets with
    | nil => simp at hsm
    | cons x rest =>
      rcases x with ⟨r_x, ℓ_x, q_x, u_pl⟩
      rw [ShrTokMatch_cons_cons] at hsm
      rcases hsm with ⟨rfl, rfl, hmatch, hsz, htail⟩
      simp only [hhr, Bool.false_eq_true, ↓reduceIte, ShrTokMatch.nil_iff] at htail
      subst htail
      have hsm_orig : ShrTokMatch [(r_x, ℓ_x, q_x, u_pl)] (llbcShrLeavesDag (.ref r_x τ) (.borrowShr ℓ_x) hv) := by
        rw [llbcShrLeavesDag_eq_llbcShrLeaves, llbcShrLeaves, ShrTokMatch_cons_cons]
        exact ⟨rfl, rfl, hmatch, hsz, by simp [hhr]⟩
      refine ⟨[], [⟨r_x, τ, ℓ, ℓ_x, q_x, u_pl, hv, Bool.true, Val.mkSym σ τ, Bool.true, σ,
          fun _ => rfl, fun _ => ⟨hflat, hnoRefInRef, hnoTopRef, hsz⟩, fun h => by simp at h⟩],
        _, _, RetOutBundleDag.of_shared hflat hnoRefInRef hnoTopRef hsm_orig, by nofun, ?_, ?_, ?_, ?_, ?_⟩
      · intro e he; simp only [List.mem_singleton] at he; subst he
        exact ⟨by simp [Ty.allRegions], hfreshLoan⟩
      · intro s hs
        by_cases hnb : τ.hasBorrows = Bool.false <;> simp [hnb] at hs
        · subst hs; exact hfreshSym
      · intro r _ _ _ hvs hlen
        dsimp only
        have hm_nil : llbcMutProjSlotsAt r (Ty.ref r_x τ) (.borrowShr ℓ_x) = [] := rfl
        have hd_nil : llbcDagRetMutProjSlotsAt r (Ty.ref r_x τ) (.borrowShr ℓ_x) = [] := rfl
        rw [hm_nil, hd_nil] at hlen ⊢
        cases hvs with
        | nil => by_cases hr : r = r_x <;> simp [hr, absProjMutInputs, concreteProjMut] <;>
            (iintro _; ipureintro; trivial)
        | cons _ _ => simp at hlen
      · intro r _ _
        dsimp only
        have htok_nil : shrTokAt r ((if hbor : τ.hasBorrows = Bool.true then
            [⟨σ, τ, hv, .shared u_pl [], [], Bool.false, Ty.flatMut_imp_nestedMutShapeOk hflat, hnoRefInRef, hbor,
              (by nofun), ⟨hflat, hnoTopRef, rfl, rfl, (by simp only [hbor, ↓reduceIte] at hmatch; exact hmatch.1), hsz, rfl⟩⟩] else []).flatMap RetSymBLeafDag.shrRets) = [] := by
          by_cases hbor : τ.hasBorrows = Bool.true <;> simp [hbor, shrTokAt]
        have hadt_nil : adtShrSlotsAt r (Ty.ref r_x τ) (.borrowShr ℓ_x) = [] := rfl
        have hdag_nil : llbcDagAdtShrSlotsAt r (Ty.ref r_x τ) (.borrowShr ℓ_x) = [] := rfl
        rw [htok_nil, hadt_nil, hdag_nil]
        simp only [List.append_nil, rawShrTokBag, concreteProjShr]
        by_cases hr : r = r_x <;> simp [absProjShrInputs] <;>
          (iintro _; ipureintro; trivial)
      · intro L' S' S_sym' ρ_abs _ hE _ _
        obtain ⟨hL', hS'⟩ := hE _ List.mem_cons_self
        simp only [List.filter_cons, ↓reduceIte, List.filter_nil, List.map_cons, List.map_nil,
          shrFoldNested, List.foldr]
        dsimp only [rawShrTokBag, rawShrTok, OwnValFrac, OwnValLoanFrac]
        iintro ⟨⟨%a_pl, Htok', #Haddr⟩, _⟩
        iexists FracMap.empty, q_x.half, a_pl, u_pl, hv
        isplitl []
        · ipureintro; rw [FracMap.add_empty]
          exact ⟨congrArg LLBC.Val.borrowShr hL'.symm, hS', rfl, rfl, rfl⟩
        · rw [hL', PosFrac.half_toShrFrac]; iframe Htok' Haddr
  | @sharedUnfold ρ τ ℓ v_in A_in P_in hbor hunf hfreshLoan hinner hdisjLoan ih =>
    obtain ⟨ℓ_pl, rfl, _⟩ := htm.inv_shr_ref
    have hhr := hasRef_of_canUnfoldShared_of_hasBorrows_out hunf hbor
    dsimp only [llbcShrLeavesDag] at hsm
    cases shrRets with
    | nil => simp at hsm
    | cons x rest =>
      rcases x with ⟨r_x, ℓ_x, q_x, u_pl⟩
      rw [ShrTokMatch_cons_cons] at hsm
      rcases hsm with ⟨rfl, rfl, hmatch, hsz, htail⟩
      simp only [hhr, ↓reduceIte] at htail
      have hsym_shr : SymTyMatchesShr τ u_pl hv := by
        simp only [hbor, ↓reduceIte] at hmatch; exact hmatch.1
      cases hsp : splitCallShrFor τ u_pl rest with
      | none => rw [hsp] at htail; cases htail
      | some p =>
        rcases p with ⟨xs_sub, xs_after⟩
        rw [hsp] at htail; dsimp only at htail
        rcases htail with ⟨hsub, hafter⟩
        rw [ShrTokMatch.nil_iff] at hafter; subst hafter
        have happ := (splitShrListFor_eq_some_append _ hsp).1
        rw [List.append_nil] at happ; subst happ
        have htm_in := hsym_shr.to_tyMatchesLLBCDag_of_canUnfoldShared hunf
        obtain ⟨muts_in, shrs_in, syms_in, symBs_in, hb_in, hm_in, he_in, hs_in, hmut_in, hshr_in, _⟩ :=
          ih htm_in ((llbcShrLeavesDag_eq_llbcShrLeaves τ u_pl hv).symm ▸ hsub)
        have hb := RetOutBundleDag.of_sharedUnfold (ρ := r_x) (ℓ_pl := ℓ_x) (q := q_x)
          hbor hunf hinner hdisjLoan htm_in hsz hb_in
        refine ⟨[], _, syms_in, symBs_in, hb, by nofun, ?_, hs_in, ?_, ?_, ?_⟩
        · intro e he
          rcases List.mem_cons.mp he with rfl | he'
          · exact ⟨by simp [Ty.allRegions], hfreshLoan⟩
          · obtain ⟨e₀, he₀, rfl⟩ := List.mem_map.mp he'
            exact ⟨by simp [Ty.allRegions, (he_in e₀ he₀).1], (he_in e₀ he₀).2⟩
        · intro r S_sym' hS _ hvs hlen
          have hnil₀ : llbcMutProjSlotsAt r (Ty.ref r_x τ) (.borrowShr ℓ_x) = [] := rfl
          have hd_nil₀ : llbcDagRetMutProjSlotsAt r (Ty.ref r_x τ) (.borrowShr ℓ_x) = [] := rfl
          rw [hnil₀, hd_nil₀] at hlen ⊢
          cases hvs with
          | nil =>
            dsimp only
            have hnin : llbcMutProjSlotsAt r τ u_pl = [] := llbcMutProjSlotsAt_eq_nil_of_canUnfoldShared_out hunf
            have hdin : llbcDagRetMutProjSlotsAt r τ u_pl = [] :=
              llbcDagRetMutProjSlotsAt_eq_nil_of_flatMut_out (Ty.canUnfoldShared_flatMut hunf)
            have hlen_in : ([] : List DataVal).length =
                (llbcMutProjSlotsAt r τ u_pl ++ llbcDagRetMutProjSlotsAt r τ u_pl).length := by
              simp [hnin, hdin]
            have h := hmut_in r S_sym' hS (.inl hnin) [] hlen_in
            simp only [hnin, hdin, List.append_nil, concreteProjMut] at h ⊢
            exact h
          | cons _ _ => simp at hlen
        · intro r S_sym' hS
          dsimp only
          have h1 := hshr_in r S_sym' hS
          have hadt_in : adtShrSlotsAt r τ u_pl = [] :=
            adtShrSlotsAt_eq_nil_of_canUnfoldShared_out hunf
          have hdag_in : llbcDagAdtShrSlotsAt r τ u_pl = [] :=
            llbcDagAdtShrSlotsAt_eq_nil_of_flatMut_out (Ty.canUnfoldShared_flatMut hunf)
          have hadt_top : adtShrSlotsAt r (Ty.ref r_x τ) (.borrowShr ℓ_x) = [] := rfl
          have hdag_top : llbcDagAdtShrSlotsAt r (Ty.ref r_x τ) (.borrowShr ℓ_x) = [] := rfl
          rw [hadt_in, hdag_in, List.append_nil] at h1
          rw [hadt_top, hdag_top, List.append_nil]
          exact h1
        · intro L' S' S_sym' ρ_abs _ hE _ _
          have hE' := hE _ List.mem_cons_self
          have hfilt_tail : (shrs_in.map fun e => { e with isInRet := Bool.false }).filter
              RetShrLeafDag.isInRet = [] :=
            List.filter_eq_nil_iff.mpr fun x hx => by
              obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx; simp
          rw [List.filter_cons]
          dsimp only
          simp only [↓reduceIte, hfilt_tail, List.map_cons, List.map_nil, shrFoldNested, List.foldr]
          dsimp only [rawShrTokBag, rawShrTok, OwnValFrac, OwnValLoanFrac]
          iintro ⟨⟨%a_pl, Htok', #Haddr⟩, _⟩
          iexists FracMap.empty, q_x.half, a_pl, u_pl, hv
          isplitl []
          · ipureintro; rw [FracMap.add_empty]
            exact ⟨congrArg LLBC.Val.borrowShr hE'.1.symm, hE'.2, rfl, rfl, rfl⟩
          · rw [hE'.1, PosFrac.half_toShrFrac]; iframe Htok' Haddr
  | @«mut» ρ τ σ ℓ hnoBor hfreshSym hfreshLoan =>
    obtain ⟨ℓ_pl, v_in_llbc, rfl, hown⟩ := htm.inv_mut_plain hnoBor
    refine ⟨[⟨ρ, τ, ℓ, ℓ_pl, σ, v_in_llbc, hv, .inl hnoBor⟩], [], [⟨σ, τ, hv, hown.valHasType⟩], [],
      RetOutBundleDag.of_mut hnoBor hown hsm, ?_, by nofun, ?_, ?_, ?_, ?_⟩
    · intro m hm; simp only [List.mem_singleton] at hm; subst hm
      exact ⟨by simp [Ty.allRegions], hfreshLoan⟩
    · intro s hs; simp only [List.mem_singleton] at hs; subst hs; exact hfreshSym
    · intro r _ _ _ hvs hlen
      have hm_nil : llbcMutProjSlotsAt r (Ty.refMut ρ τ) (.borrowMut ℓ_pl v_in_llbc) = [] := rfl
      have hd_nil : llbcDagRetMutProjSlotsAt r (Ty.refMut ρ τ) (.borrowMut ℓ_pl v_in_llbc) = [] := by
        simp [llbcDagRetMutProjSlotsAt, llbcDagParamMutSlotsAt, hnoBor]
      rw [hm_nil, hd_nil] at hlen ⊢
      cases hvs with
      | nil =>
        dsimp only; by_cases hr : r = ρ <;> simp [hr, absProjMutInputs, concreteProjMut] <;>
          (iintro _; ipureintro; trivial)
      | cons _ _ => simp at hlen
    · intro r _ _
      have ha_nil : adtShrSlotsAt r (Ty.refMut ρ τ) (.borrowMut ℓ_pl v_in_llbc) = [] := rfl
      have hd_nil : llbcDagAdtShrSlotsAt r (Ty.refMut ρ τ) (.borrowMut ℓ_pl v_in_llbc) = [] := by
        simp [llbcDagAdtShrSlotsAt, hnoBor]
      rw [ha_nil, hd_nil]
      dsimp only
      by_cases hr : r = ρ <;> simp [hr, absProjShrInputs, shrTokAt, rawShrTokBag, concreteProjShr] <;>
        (iintro _; ipureintro; trivial)
    · intro L' S' S_sym' ρ_abs hL _ hs _
      simp only [List.filter_nil, List.map_nil, shrFoldNested]
      have hL' := hL _ List.mem_cons_self
      have hs' := hs _ List.mem_cons_self
      dsimp only [rawShrTokBag, OwnValFrac]
      iintro _
      iexists FracMap.empty
      dsimp only [OwnValLoanFrac]
      iexists v_in_llbc
      isplitl []
      · ipureintro; exact hL'.symm ▸ rfl
      · ipureintro; exact ⟨hs', hown, hown.sizeof_eq, rfl, rfl⟩
  | @refMutNested ρ' τ_in ℓ σ hbor hshape hnoSelf hfreshLoan hfreshSym hnoRefInRef =>
    cases htm with
    | plain hnb_abs _ => simp [Ty.hasBorrows] at hnb_abs
    | «mut» hnb_abs _ => rw [hbor] at hnb_abs; cases hnb_abs
    | @mutProj _ _ ℓ_pl v_in_llbc _ _ _ hsym =>
      have hsm_in : ShrTokMatch shrRets (llbcShrLeavesDag τ_in v_in_llbc hv) := by
        dsimp only [llbcShrLeavesDag] at hsm
        by_cases hhr : τ_in.hasRef = Bool.true
        · simp only [hhr, ↓reduceIte] at hsm; exact hsm
        · have hhr_f := Bool.eq_false_iff.mpr hhr
          simp only [hhr_f, Bool.false_eq_true, ↓reduceIte] at hsm
          rw [llbcShrLeavesDag_eq_nil_of_hasRef_false_out hhr_f]; exact hsm
      have htm_in := TyMatchesLLBCDag.of_symTyMatchesOwn hsym hshape
      refine ⟨_, [], [], _, RetOutBundleDag.of_refMutNested hbor hshape hnoSelf hnoRefInRef hsym hsm_in,
        ?_, by nofun, by nofun, ?_, ?_, ?_⟩
      · intro m hm; simp only [List.mem_singleton] at hm; subst hm
        exact ⟨by simp [Ty.allRegions], hfreshLoan⟩
      · intro r S_sym' hS _ hvs hlen
        have hbS : S_sym' σ = some (.owned v_in_llbc (shrRets.map fun x => (x.2.1, x.2.2.1, x.2.2.2))) :=
          (hS _ List.mem_cons_self)
        dsimp only
        have hm_nil : llbcMutProjSlotsAt r (Ty.refMut ρ' τ_in) (.borrowMut ℓ_pl v_in_llbc) = [] := rfl
        rw [hm_nil, List.nil_append] at hlen ⊢
        dsimp only [llbcDagRetMutProjSlotsAt, llbcDagParamMutSlotsAt] at hlen ⊢
        by_cases hcr : τ_in.containsRegion r = Bool.true
        · have hne : (ρ' != r) = Bool.true := by
            simp only [bne_iff_ne, ne_eq]
            intro heq; subst heq; rw [hnoSelf] at hcr; cases hcr
          simp only [hcr, ↓reduceIte, hne, hbor, hshape, Bool.and_self] at hlen ⊢
          cases hgb : giveBackDataTy? [r] τ_in with
          | none =>
            simp only [giveBackDataTyDag?, hgb, Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
              List.length_nil] at hlen ⊢
            cases hvs with
            | nil =>
              simp only [absProjMutInputs, hgb, concreteProjMut]
              iintro _; ipureintro; trivial
            | cons _ _ => simp at hlen
          | some dt =>
            simp only [giveBackDataTyDag?, hgb, Option.isSome_some, ↓reduceIte, List.length_singleton] at hlen ⊢
            rcases hvs with _ | ⟨hv₀, _ | _⟩ <;> simp at hlen
            dsimp only [absProjMutInputs, AbsProj.projLoansSlotData?, giveBackDataTy?, concreteProjMut]
            rw [hgb]; dsimp only [projMutAtom]; rw [hbS]; dsimp only [SymReal.lv]
            iintro ⟨H, _⟩
            isplitl [H]; · iexact H
            · ipureintro; trivial
        · have hcr_f := Bool.eq_false_iff.mpr hcr
          simp only [hcr_f, Bool.false_eq_true, ↓reduceIte, Bool.and_false, List.length_nil] at hlen ⊢
          cases hvs with
          | nil => simp [absProjMutInputs, concreteProjMut]; iintro _; ipureintro; trivial
          | cons _ _ => simp at hlen
      · intro r S_sym' hS
        have hbS := hS _ List.mem_cons_self
        dsimp only
        have ha_nil : adtShrSlotsAt r (Ty.refMut ρ' τ_in) (.borrowMut ℓ_pl v_in_llbc) = [] := rfl
        rw [ha_nil, List.nil_append]
        dsimp only [llbcDagAdtShrSlotsAt]
        by_cases hcr : τ_in.containsRegion r = Bool.true
        · have hne : (ρ' != r) = Bool.true := by
            simp only [bne_iff_ne, ne_eq]
            intro heq; subst heq; rw [hnoSelf] at hcr; cases hcr
          simp only [hcr, ↓reduceIte, hne, hbor, hshape, Bool.and_true, absProjShrInputs, projShrAtom,
            List.flatMap_cons, List.flatMap_nil, List.append_nil]
          rw [hbS]; dsimp only [SymReal.shrOrig, SymReal.lv]
          have hiff := projResShr_iff_rawShrTokBag_concreteProjShr_of_nestedMutShapeOk (GF := GF)
            (γt := γt) (r := r) htm_in hshape hsm_in
          iintro ⟨H, _⟩
          iapply hiff.mp; iexact H
        · have hcr_f := Bool.eq_false_iff.mpr hcr
          simp only [hcr_f, Bool.false_eq_true, ↓reduceIte, Bool.and_false, List.flatMap_cons,
            List.flatMap_nil, List.append_nil, absProjShrInputs]
          rw [shrTokAt_eq_nil_of_containsRegion_false_dag htm_in hsm_in hcr_f]
          simp only [rawShrTokBag, concreteProjShr]
          iintro H; isplitl [H]; · iexact H
          · ipureintro; trivial
      · intro L' S' S_sym' ρ_abs hL _ _ hB
        have hL' := hL _ List.mem_cons_self
        have hB' := hB _ List.mem_cons_self
        simp only [List.filter_nil, List.map_nil, shrFoldNested]
        dsimp only [rawShrTokBag, OwnValFrac]
        iintro _
        iexists FracMap.empty
        dsimp only [OwnValLoanFrac]
        iexists v_in_llbc
        isplitl []
        · ipureintro; exact hL'.symm ▸ rfl
        · iexists (shrRets.map fun x => (x.2.1, x.2.2.1, x.2.2.2))
          ipureintro
          exact ⟨hB'.2 rfl, hB'.1, hsym, hsm_in.to_symShrTokMatch_of_nestedMutShapeOk hshape,
            hsym.sizeof_eq, rfl, rfl⟩
  | @symProj τ σ hbor hflat hfresh hhead hnoRefInRef =>
    have hshape := Ty.flatMut_imp_nestedMutShapeOk hflat
    have hsym := htm.to_symTyMatchesOwn_of_shrTokMatch hshape hsm
    refine ⟨[], [], [], _, RetOutBundleDag.of_symProj hbor hflat hhead hnoRefInRef htm hsm,
      by nofun, by nofun, by nofun, ?_, ?_, ?_⟩
    · intro r S_sym' hS _ hvs hlen
      have hbS := hS _ List.mem_cons_self
      rw [llbcDagRetMutProjSlotsAt_eq_nil_of_flatMut_out hflat, List.append_nil] at hlen ⊢
      dsimp only
      by_cases hcr : τ.containsRegion r = Bool.true
      · simp only [hcr, ↓reduceIte]
        have heq_slots : llbcMutProjSlotsAt r τ v_llbc =
            if (giveBackDataTy? [r] τ).isSome then [(τ, v_llbc)] else [] := by
          cases htm with
          | left _ _ =>
            dsimp only [llbcMutProjSlotsAt]
            cases giveBackDataTy? [r] _ <;> simp [hbor]
          | right _ _ =>
            dsimp only [llbcMutProjSlotsAt]
            cases giveBackDataTy? [r] _ <;> simp [hbor]
          | @adt s _ _ _ _ hbr_s _ _ _ =>
            dsimp only [llbcMutProjSlotsAt]
            have hbr_type : s.regionArgs = [] → s.typeArgs.hasBorrows = Bool.true := by
              intro hr; rw [LLBC.AdtSpec.hasBorrows_eq] at hbr_s; simp [hr] at hbr_s; exact hbr_s
            cases giveBackDataTy? [r] _ <;> simp
            exact hbr_type
          | plain hnb_s _ => rw [hnb_s] at hbor; cases hbor
          | _ => simp [Ty.isSymProjHeadDag] at hhead
        rw [heq_slots] at hlen ⊢
        cases hgb : giveBackDataTy? [r] τ with
        | none =>
          simp only [hgb, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at hlen ⊢
          cases hvs with
          | nil =>
            simp only [absProjMutInputs, hgb, concreteProjMut]
            iintro _; ipureintro; trivial
          | cons _ _ => simp at hlen
        | some dt =>
          simp only [hgb, Option.isSome_some, ↓reduceIte] at hlen ⊢
          rcases hvs with _ | ⟨hv₀, _ | _⟩ <;> simp at hlen
          dsimp only [absProjMutInputs, AbsProj.projLoansSlotData?, concreteProjMut]
          rw [hgb]; dsimp only [projMutAtom]; rw [hbS]; dsimp only [SymReal.lv]
          iintro ⟨H, _⟩
          isplitl [H]; · iexact H
          · ipureintro; trivial
      · have hcr_f := Bool.eq_false_iff.mpr hcr
        rw [llbcMutProjSlotsAt_eq_nil_of_containsRegion_false_out hcr_f] at hlen ⊢
        simp only [hcr_f, Bool.false_eq_true, ↓reduceIte, List.length_nil] at hlen ⊢
        cases hvs with
        | nil => simp [absProjMutInputs, concreteProjMut]; iintro _; ipureintro; trivial
        | cons _ _ => simp at hlen
    · intro r S_sym' hS
      have hbS := hS _ List.mem_cons_self
      rw [llbcDagAdtShrSlotsAt_eq_nil_of_flatMut_out hflat, List.append_nil]
      dsimp only
      by_cases hcr : τ.containsRegion r = Bool.true
      · simp only [hcr, ↓reduceIte, absProjShrInputs, projShrAtom,
          List.flatMap_cons, List.flatMap_nil, List.append_nil]
        rw [hbS]; dsimp only [SymReal.shrOrig, SymReal.lv]
        have hiff := projResShr_iff_rawShrTokBag_concreteProjShr_of_nestedMutShapeOk (GF := GF)
          (γt := γt) (r := r) htm hshape hsm
        iintro ⟨H, _⟩
        iapply hiff.mp; iexact H
      · have hcr_f := Bool.eq_false_iff.mpr hcr
        simp only [hcr_f, Bool.false_eq_true, ↓reduceIte, List.flatMap_cons, List.flatMap_nil,
          List.append_nil, absProjShrInputs]
        rw [shrTokAt_eq_nil_of_containsRegion_false_dag htm hsm hcr_f,
          adtShrSlotsAt_eq_nil_of_containsRegion_false_out hcr_f]
        simp only [rawShrTokBag, concreteProjShr]
        iintro H; isplitl [H]; · iexact H
        · ipureintro; trivial
    · intro L' S' S_sym' ρ_abs _ _ _ hB
      have hB' := hB _ List.mem_cons_self
      simp only [List.filter_nil, List.map_nil, shrFoldNested]
      dsimp only [rawShrTokBag, OwnValFrac]
      iintro _
      iexists FracMap.empty
      dsimp only [OwnValLoanFrac]
      iexists (shrRets.map fun x => (x.2.1, x.2.2.1, x.2.2.2))
      ipureintro
      exact ⟨hB'.2 rfl, hB'.1, hsym, hsm.to_symShrTokMatch_of_nestedMutShapeOk hshape,
        hsym.sizeof_eq, rfl, rfl⟩

/-! ## Section 3: `hedge_call` / `buildDagAbsList` / Child-Edge Resource Bridge -/

private theorem flatMap_eq_of_eq_of_length_eq {α β : Type}
    {f g : α → List β} {xs : List α}
    (hlen : ∀ a ∈ xs, (f a).length = (g a).length)
    (heq : xs.flatMap f = xs.flatMap g) :
    ∀ a ∈ xs, f a = g a := by
  induction xs with
  | nil => intro _ ha; cases ha
  | cons a xs ih =>
    simp only [List.flatMap_cons] at heq
    obtain ⟨hhead, htail⟩ := List.append_inj heq (hlen a List.mem_cons_self)
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact hhead
    · exact ih (fun b hb => hlen b (List.mem_cons_of_mem _ hb)) htail x hx'

private theorem lookupDagAbsId?_isSome_of_mem {ids : List AbsId} {rs : List RegionVar}
    (hlen : ids.length = rs.length) {r : RegionVar} (hr : r ∈ rs) :
    (lookupDagAbsId? (ids.zip rs) r).isSome = Bool.true := by
  induction rs generalizing ids with
  | nil => cases hr
  | cons r₀ rs ih =>
    cases ids with
    | nil => simp at hlen
    | cons id ids =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      rcases List.mem_cons.mp hr with rfl | htl
      · simp [lookupDagAbsId?]
      · dsimp only [List.zip_cons_cons, lookupDagAbsId?, List.findSome?_cons]
        cases (r₀ == r)
        · exact ih hlen htl
        · rfl

private theorem filterMap_optionMap_eq_map {α β γ : Type} (l : List α)
    (opt : α → Option γ) (f : α → β) (hsome : ∀ a ∈ l, (opt a).isSome = Bool.true) :
    l.filterMap (fun a => (opt a).map (fun _ => f a)) = l.map f := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have ha := hsome a List.mem_cons_self
    cases hopt : opt a with
    | none => simp [hopt] at ha
    | some _ =>
      simp only [List.filterMap_cons, hopt, Option.map_some, List.map_cons]
      exact congrArg _ (ih fun x hx => hsome x (List.mem_cons_of_mem _ hx))

private theorem map_eq_of_mem {α β : Type} {f g : α → β} {l : List α}
    (h : l.map f = l.map g) : ∀ a ∈ l, f a = g a := by
  induction l with
  | nil => intro _ ha; cases ha
  | cons x l ih =>
    simp only [List.map_cons, List.cons.injEq] at h
    intro a ha
    rcases List.mem_cons.mp ha with rfl | ha'
    · exact h.1
    · exact ih h.2 a ha'

theorem buildDagAbsList_edgeOutTys_eq_of_hedge_call
    {fd : FunDecl} {absIds pipeIds : List AbsId}
    {pipeVals : RegionVar → List Val} {pipeProjs : RegionVar → List AbsProj}
    {mainVals : RegionVar → List Val} {mainProjs : RegionVar → List AbsProj}
    {pipeChildTys : RegionVar → List DataTy}
    {outerEdgeTys outlEdgeTys : RegionVar → RegionVar → List DataTy}
    (hlenAbs : absIds.length = fd.regions.length)
    (hlenPipe : pipeIds.length = fd.nestedInnerRegionsDag.length)
    (hedge_call :
      (buildDagAbsList fd.regions fd.nestedInnerRegionsDag absIds pipeIds
        (outerRegionsOfInnerDagTys (fd.params.map Prod.snd) fd.retTy) fd.outlives
        pipeVals pipeProjs mainVals mainProjs
        pipeChildTys outerEdgeTys outlEdgeTys (fd.hasMutSignature || !fd.isPureShrCallee)).map
        (fun A => A.edgeOutTys.map Prod.snd) =
      fd.callExpectedEdgeTysDag) :
    (∀ ρ ∈ fd.nestedInnerRegionsDag, pipeChildTys ρ = fd.remSlotTysFor ρ) ∧
    (∀ ρ ∈ fd.regions, ∀ r_in ∈ fd.nestedInnerRegionsDag,
      ρ ∈ outerRegionsOfInnerDagTys (fd.params.map Prod.snd) fd.retTy r_in →
      outerEdgeTys ρ r_in = fd.dagOuterEdgeDataTysAt ρ r_in) ∧
    (∀ ρ ∈ fd.regions, ∀ r_long ∈ fd.regions,
      ρ ∈ outlivesChildrenFor fd.regions fd.nestedInnerRegionsDag
        (outerRegionsOfInnerDagTys (fd.params.map Prod.snd) fd.retTy) fd.outlives r_long →
      outlEdgeTys ρ r_long = fd.remEdgeSlotTysFor ρ r_long) := by
  let paramTys := fd.params.map Prod.snd
  let nestedInner := fd.nestedInnerRegionsDag
  let outerOf := outerRegionsOfInnerDagTys paramTys fd.retTy
  let outlChildren := outlivesChildrenFor fd.regions nestedInner outerOf fd.outlives
  let f : RegionVar → List (List (List DataTy)) := fun ρ =>
    let nestE := (nestedInner.filter (fun r_in => (outerOf r_in).contains ρ)).map (outerEdgeTys ρ)
    let outlE := (fd.regions.filter (fun r_long => (outlChildren r_long).contains ρ)).map (outlEdgeTys ρ)
    if nestedInner.contains ρ then [[pipeChildTys ρ], nestE ++ outlE] else [nestE ++ outlE]
  let g : RegionVar → List (List (List DataTy)) := fun ρ =>
    let nestE := (nestedInner.filter (fun r_in => (outerOf r_in).contains ρ)).map (fd.dagOuterEdgeDataTysAt ρ)
    let outlE := (fd.regions.filter (fun r_long => (outlChildren r_long).contains ρ)).map (fd.remEdgeSlotTysFor ρ)
    if nestedInner.contains ρ then [[fd.remSlotTysFor ρ], nestE ++ outlE] else [nestE ++ outlE]
  have hfg : fd.regions.flatMap f = fd.regions.flatMap g := by
    have hmap :
        (buildDagAbsList fd.regions nestedInner absIds pipeIds outerOf fd.outlives
          pipeVals pipeProjs mainVals mainProjs
          pipeChildTys outerEdgeTys outlEdgeTys (fd.hasMutSignature || !fd.isPureShrCallee)).map
          (fun A => A.edgeOutTys.map Prod.snd) = fd.regions.flatMap f := by
      simp only [buildDagAbsList, List.map_flatMap]
      congr 1; funext ρ
      have hnest : ∀ ρ',
          (nestedInner.filter (fun r_in => (outerOf r_in).contains ρ')).filterMap
            (fun r_in => (lookupDagAbsId? (pipeIds.zip nestedInner) r_in).map (fun _ => outerEdgeTys ρ' r_in)) =
          (nestedInner.filter (fun r_in => (outerOf r_in).contains ρ')).map (outerEdgeTys ρ') :=
        fun ρ' => filterMap_optionMap_eq_map _ _ _ fun r_in hr_in =>
          lookupDagAbsId?_isSome_of_mem hlenPipe (List.mem_filter.mp hr_in).1
      have houtl : ∀ ρ',
          (fd.regions.filter (fun r_long => (outlChildren r_long).contains ρ')).filterMap
            (fun r_long => (lookupDagAbsId? (absIds.zip fd.regions) r_long).map (fun _ => outlEdgeTys ρ' r_long)) =
          (fd.regions.filter (fun r_long => (outlChildren r_long).contains ρ')).map (outlEdgeTys ρ') :=
        fun ρ' => filterMap_optionMap_eq_map _ _ _ fun r_long hr_long =>
          lookupDagAbsId?_isSome_of_mem hlenAbs (List.mem_filter.mp hr_long).1
      have hsnd_eq : ∀ {α β γ : Type} (l : List α) (opt : α → Option β) (g' : α → γ),
          (l.filterMap (fun a => (opt a).map (fun b => (b, g' a)))).map Prod.snd =
          l.filterMap (fun a => (opt a).map (fun _ => g' a)) := by
        intro α β γ l opt g'; induction l with
        | nil => rfl
        | cons a l ih => cases hopt : opt a <;> simp [hopt, ih]
      dsimp only [f]
      by_cases hni : nestedInner.contains ρ = Bool.true
      · simp only [hni, ↓reduceIte, List.map_cons, List.map_nil, List.map_append]
        rw [hsnd_eq, hnest ρ, hsnd_eq, houtl ρ]
      · have hni_f : nestedInner.contains ρ = Bool.false := Bool.eq_false_iff.mpr hni
        simp only [hni_f, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.map_nil, List.map_append]
        rw [hsnd_eq, hnest ρ, hsnd_eq, houtl ρ]
    rw [← hmap]; exact hedge_call
  have hlen : ∀ ρ ∈ fd.regions, (f ρ).length = (g ρ).length := fun ρ _ => by
    dsimp only [f, g]; split <;> rfl
  have hper := flatMap_eq_of_eq_of_length_eq hlen hfg
  refine ⟨fun ρ hni => ?_, fun ρ hρ r_in hr_in hout => ?_, fun ρ hρ r_long hr_long hchild => ?_⟩
  · have hρ := fd.nestedInnerRegionsDag_sub ρ hni
    have heq := hper ρ hρ
    dsimp only [f, g] at heq
    have hc : nestedInner.contains ρ = Bool.true := List.contains_iff_mem.mpr hni
    simp only [hc, ↓reduceIte, List.cons.injEq] at heq
    exact heq.1.1
  · have heq := hper ρ hρ
    dsimp only [f, g] at heq
    have happ :
        (nestedInner.filter (fun r_in => (outerOf r_in).contains ρ)).map (outerEdgeTys ρ) ++
          (fd.regions.filter (fun r_long => (outlChildren r_long).contains ρ)).map (outlEdgeTys ρ) =
        (nestedInner.filter (fun r_in => (outerOf r_in).contains ρ)).map (fd.dagOuterEdgeDataTysAt ρ) ++
          (fd.regions.filter (fun r_long => (outlChildren r_long).contains ρ)).map (fd.remEdgeSlotTysFor ρ) := by
      by_cases hni : nestedInner.contains ρ = Bool.true
      · simp only [hni, ↓reduceIte, List.cons.injEq] at heq; exact heq.2.1
      · have hnc : nestedInner.contains ρ = Bool.false := Bool.eq_false_iff.mpr hni
        simp only [hnc, Bool.false_eq_true, ↓reduceIte, List.cons.injEq] at heq; exact heq.1
    obtain ⟨hnest, _⟩ := List.append_inj happ (by simp)
    have hmem : r_in ∈ nestedInner.filter (fun r_in => (outerOf r_in).contains ρ) :=
      List.mem_filter.mpr ⟨hr_in, List.contains_iff_mem.mpr hout⟩
    exact map_eq_of_mem hnest r_in hmem
  · have heq := hper ρ hρ
    dsimp only [f, g] at heq
    have happ :
        (nestedInner.filter (fun r_in => (outerOf r_in).contains ρ)).map (outerEdgeTys ρ) ++
          (fd.regions.filter (fun r_long => (outlChildren r_long).contains ρ)).map (outlEdgeTys ρ) =
        (nestedInner.filter (fun r_in => (outerOf r_in).contains ρ)).map (fd.dagOuterEdgeDataTysAt ρ) ++
          (fd.regions.filter (fun r_long => (outlChildren r_long).contains ρ)).map (fd.remEdgeSlotTysFor ρ) := by
      by_cases hni : nestedInner.contains ρ = Bool.true
      · simp only [hni, ↓reduceIte, List.cons.injEq] at heq; exact heq.2.1
      · have hnc : nestedInner.contains ρ = Bool.false := Bool.eq_false_iff.mpr hni
        simp only [hnc, Bool.false_eq_true, ↓reduceIte, List.cons.injEq] at heq; exact heq.1
    obtain ⟨_, houtl⟩ := List.append_inj happ (by simp)
    have hmem : r_long ∈ fd.regions.filter (fun r_long => (outlChildren r_long).contains ρ) :=
      List.mem_filter.mpr ⟨hr_long, List.contains_iff_mem.mpr hchild⟩
    exact map_eq_of_mem houtl r_long hmem

omit [LLBC.Iris.LLBCGS hlc GF] in
theorem concreteChildEdgesIn_iff_absChildOutInputs
    (edge : RegionVar → RegionVar → List DataVal → IProp GF)
    (ctx : NestedResCtx GF) (consReg : RegionVar) (consId : AbsId) :
    ∀ {parents : List (RegionVar × Nat)} {prodIds : List AbsId} {hvs : List DataVal},
      List.Forall₂ (fun p pid =>
        (ctx.edgeChildTys pid consId).length = p.2 ∧
        ∀ xs, edge p.1 consReg xs ⊣⊢ ctx.remAbs pid consId xs) parents prodIds →
      concreteChildEdgesIn (GF := GF) edge consReg parents hvs ⊣⊢
        absChildOutInputs (GF := GF) ctx consId prodIds hvs
  | [], [], [], .nil => .rfl
  | [], [], _ :: _, .nil => .rfl
  | (prodReg, n) :: parents, pid :: prodIds, hvs, .cons ⟨hlen, hedge⟩ hrest => by
    dsimp only [concreteChildEdgesIn, absChildOutInputs]
    rw [hlen]
    split
    · exact BI.sep_congr (hedge _) (concreteChildEdgesIn_iff_absChildOutInputs edge ctx consReg consId hrest)
    · exact .rfl

omit [LLBC.Iris.LLBCGS hlc GF] in
theorem concreteChildEdgesOut_iff_absChildOutOutputs
    (edge : RegionVar → RegionVar → List DataVal → IProp GF)
    (ctx : NestedResCtx GF) (prodReg : RegionVar) (prodId : AbsId) :
    ∀ {targets : List (RegionVar × Nat)} {consIds : List AbsId} {cvs : List DataVal},
      List.Forall₂ (fun t cid =>
        (ctx.edgeChildTys prodId cid).length = t.2 ∧
        ∀ xs, edge prodReg t.1 xs ⊣⊢ ctx.remAbs prodId cid xs) targets consIds →
      concreteChildEdgesOut (GF := GF) edge prodReg targets cvs ⊣⊢
        absChildOutOutputs (GF := GF) ctx prodId consIds cvs
  | [], [], [], .nil => .rfl
  | [], [], _ :: _, .nil => .rfl
  | (consReg, n) :: targets, cid :: consIds, cvs, .cons ⟨hlen, hedge⟩ hrest => by
    dsimp only [concreteChildEdgesOut, absChildOutOutputs]
    rw [hlen]
    split
    · exact BI.sep_congr (hedge _) (concreteChildEdgesOut_iff_absChildOutOutputs edge ctx prodReg prodId hrest)
    · exact .rfl

omit [LLBC.Iris.LLBCGS hlc GF] in
theorem concreteChildEdgesShrIn_iff_absChildOutShrInputs
    (edgeShr : RegionVar → RegionVar → IProp GF)
    (ctx : NestedResCtx GF) (consReg : RegionVar) (consId : AbsId) :
    ∀ {parents : List (RegionVar × Nat)} {prodIds : List AbsId},
      List.Forall₂ (fun p pid => edgeShr p.1 consReg ⊣⊢ ctx.remAbsShr pid consId) parents prodIds →
      ([∗list] p ∈ parents, edgeShr p.1 consReg) ⊣⊢
        absChildOutShrInputs (GF := GF) ctx consId prodIds
  | [], [], .nil => .rfl
  | (prodReg, _) :: parents, pid :: prodIds, .cons hedge hrest => by
    dsimp only [bigSepL, absChildOutShrInputs]
    exact BI.sep_congr hedge (concreteChildEdgesShrIn_iff_absChildOutShrInputs edgeShr ctx consReg consId hrest)

omit [LLBC.Iris.LLBCGS hlc GF] in
theorem concreteChildEdgesShrOut_iff_absChildOutShrOutputs
    (edgeShr : RegionVar → RegionVar → IProp GF)
    (ctx : NestedResCtx GF) (prodReg : RegionVar) (prodId : AbsId) :
    ∀ {targets : List (RegionVar × Nat)} {consIds : List AbsId},
      List.Forall₂ (fun t cid => edgeShr prodReg t.1 ⊣⊢ ctx.remAbsShr prodId cid) targets consIds →
      ([∗list] t ∈ targets, edgeShr prodReg t.1) ⊣⊢
        absChildOutShrOutputs (GF := GF) ctx prodId consIds
  | [], [], .nil => .rfl
  | (consReg, _) :: targets, cid :: consIds, .cons hedge hrest => by
    dsimp only [bigSepL, absChildOutShrOutputs]
    exact BI.sep_congr hedge (concreteChildEdgesShrOut_iff_absChildOutShrOutputs edgeShr ctx prodReg prodId hrest)

end DagOutAndEdgeBridge

end LeanDev.LLBCSharp.IrisWP
