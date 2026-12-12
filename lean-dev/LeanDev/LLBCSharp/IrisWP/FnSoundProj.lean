import LeanDev.LLBCSharp.IrisWP.StmtSound

/-!
# Stage 1a Symbolic-Projector & Bundle Helpers (`FnSoundProj`)

Companion helper module for `FnSound.lean`:
1. Pure Stage 1a lemmas: region presence, `hasMutBorrows`, `mutBorrowDataTysAt`,
   `llbcMutProjSlotsAt`, `ProjResMut` → `DataValHasTy` extraction via `SemAdtEntry.hProjTy`,
   and `concreteProjShr` vanishing when `hasShrBorrows = false`.
2. Generalized `InitParamBundle`, `InitParamsBundle`, `InitSymBLeaf`, `initSymCtx`,
   `initExtSymCtx`, `initSym_wf_counts`, `InitSym.partialWF_and_loanShr`, `InitSym.stateProjWF`,
   and `InitSym.extSymCtxPin` for Stage 1a (`sharedOpaque`, `symProj`, `Val.mkSym`).
3. Public Stage 1a `RetMutLeaf`, `RetShrLeaf`, `RetSymLeaf`, `RetSymBLeaf`, `RetOutBundle`,
   and `RetOutBundle.exists_of_projOutput` plus `concreteProjMut` ↔ `absProjMutInputs` /
   `absProjMutOutputs` exit-side bridge lemmas.
-/

namespace LeanDev.LLBCSharp.IrisWP

open _root_.Iris _root_.Iris.Std _root_.Iris.Algebra _root_.Iris.BI
open _root_.Iris.ProofMode
open LeanDev.LLBCSharp

/-! ## Section 1: Pure Stage 1a Helpers (`Ty`, `Val`, `ProjResMut`, `concreteProjShr`) -/

mutual
theorem llbcTy_exists_containsRegion_of_hasBorrows :
    ∀ {t : LLBC.Ty}, t.hasBorrows = Bool.true → ∃ ρ, t.containsRegion ρ = Bool.true
  | .bool, h | .int, h | .unit, h | .rawPtr _, h => by simp [LLBC.Ty.hasBorrows] at h
  | .ref ρ _, _ | .refMut ρ _, _ => ⟨ρ, by simp [LLBC.Ty.containsRegion]⟩
  | .adt (.mk n args sz m f rs bms), h => by
    change (LLBC.AdtSpec.mk n args sz m f rs bms).hasBorrows = Bool.true at h
    rw [LLBC.AdtSpec.hasBorrows_eq, Bool.or_eq_true] at h
    dsimp only [LLBC.AdtSpec.regionArgs, LLBC.AdtSpec.typeArgs] at h
    rcases h with hne | hargs
    · cases rs with
      | nil => simp at hne
      | cons ρ _ => exact ⟨ρ, by simp [LLBC.Ty.containsRegion, LLBC.AdtSpec.containsRegion]⟩
    · obtain ⟨ρ, hρ⟩ := llbcTyList_exists_containsRegion_of_hasBorrows hargs
      exact ⟨ρ, by simp [LLBC.Ty.containsRegion, LLBC.AdtSpec.containsRegion, hρ]⟩
  | .pair a b, h | .sum a b, h => by
    simp only [LLBC.Ty.hasBorrows, Bool.or_eq_true] at h
    rcases h with ha | hb
    · obtain ⟨ρ, hρ⟩ := llbcTy_exists_containsRegion_of_hasBorrows ha
      exact ⟨ρ, by simp [LLBC.Ty.containsRegion, hρ]⟩
    · obtain ⟨ρ, hρ⟩ := llbcTy_exists_containsRegion_of_hasBorrows hb
      exact ⟨ρ, by simp [LLBC.Ty.containsRegion, hρ]⟩
  | .unsafeCell a, h => by
    simp only [LLBC.Ty.hasBorrows] at h
    obtain ⟨ρ, hρ⟩ := llbcTy_exists_containsRegion_of_hasBorrows h
    exact ⟨ρ, by simp [LLBC.Ty.containsRegion, hρ]⟩
termination_by t => sizeOf t
decreasing_by
  all_goals (try simp_wf)
  all_goals (try simp only [LLBC.Ty.unsafeCell.sizeOf_spec, LLBC.Ty.pair.sizeOf_spec,
    LLBC.Ty.sum.sizeOf_spec, LLBC.Ty.adt.sizeOf_spec, LLBC.AdtSpec.mk.sizeOf_spec,
    LLBC.TyList.cons.sizeOf_spec, LLBC.AdtSpec.typeArgs])
  all_goals omega

theorem llbcTyList_exists_containsRegion_of_hasBorrows :
    ∀ {τs : LLBC.TyList}, τs.hasBorrows = Bool.true → ∃ ρ, τs.containsRegion ρ = Bool.true
  | .nil, h => by simp [LLBC.TyList.hasBorrows] at h
  | .cons τ τs, h => by
    simp only [LLBC.TyList.hasBorrows, Bool.or_eq_true] at h
    rcases h with h₀ | h₁
    · obtain ⟨ρ, hρ⟩ := llbcTy_exists_containsRegion_of_hasBorrows h₀
      exact ⟨ρ, by simp [LLBC.TyList.containsRegion, hρ]⟩
    · obtain ⟨ρ, hρ⟩ := llbcTyList_exists_containsRegion_of_hasBorrows h₁
      exact ⟨ρ, by simp [LLBC.TyList.containsRegion, hρ]⟩
termination_by τs => sizeOf τs
decreasing_by
  all_goals (try simp_wf)
  all_goals (try simp only [LLBC.TyList.cons.sizeOf_spec])
  all_goals omega
end

theorem Ty.exists_containsRegion_of_hasBorrows :
    ∀ {τ : Ty}, τ.hasBorrows = Bool.true → ∃ ρ, τ.containsRegion ρ = Bool.true
  | .bool, h | .int, h | .unit, h | .rawPtr _, h => by simp [Ty.hasBorrows] at h
  | .ref ρ _, _ | .refMut ρ _, _ => ⟨ρ, by simp [Ty.containsRegion]⟩
  | .pair τ₀ τ₁, h | .sum τ₀ τ₁, h => by
    simp only [Ty.hasBorrows, Bool.or_eq_true] at h
    rcases h with h₀ | h₁
    · obtain ⟨ρ, hρ⟩ := exists_containsRegion_of_hasBorrows h₀; exact ⟨ρ, by simp [Ty.containsRegion, hρ]⟩
    · obtain ⟨ρ, hρ⟩ := exists_containsRegion_of_hasBorrows h₁; exact ⟨ρ, by simp [Ty.containsRegion, hρ]⟩
  | .unsafeCell τ₀, h => by
    simp only [Ty.hasBorrows] at h
    obtain ⟨ρ, hρ⟩ := exists_containsRegion_of_hasBorrows h; exact ⟨ρ, by simp [Ty.containsRegion, hρ]⟩
  | .adt (.mk n args sz m f rs bms), h => by
    change (LLBC.AdtSpec.mk n args sz m f rs bms).hasBorrows = Bool.true at h
    rw [LLBC.AdtSpec.hasBorrows_eq, Bool.or_eq_true] at h
    dsimp only [LLBC.AdtSpec.regionArgs, LLBC.AdtSpec.typeArgs] at h
    rcases h with hne | hargs
    · cases rs with
      | nil => simp at hne
      | cons ρ _ => exact ⟨ρ, by simp [Ty.containsRegion, LLBC.AdtSpec.containsRegion]⟩
    · obtain ⟨ρ, hρ⟩ := llbcTyList_exists_containsRegion_of_hasBorrows hargs
      exact ⟨ρ, by simp [Ty.containsRegion, LLBC.AdtSpec.containsRegion, hρ]⟩

theorem tyRefRegionsMatch_refl (R : List RegionVar) (τ : Ty) : tyRefRegionsMatch R τ τ := by
  induction τ with
  | pair _ _ ih₀ ih₁ => exact ⟨ih₀, ih₁⟩
  | sum _ _ ih₀ ih₁ => exact ⟨ih₀, ih₁⟩
  | ref _ _ ih => exact ⟨Iff.rfl, ih⟩
  | refMut _ _ ih | unsafeCell _ ih => exact ih
  | bool | int | unit | rawPtr _ | adt _ => trivial

theorem tyNoRefInRef_of_noRefInRef {τ : Ty} (h : τ.noRefInRef = Bool.true) :
    tyNoRefInRef τ = Bool.true := by
  rwa [tyNoRefInRef_eq]

private theorem llbcTyList_allRegions_sub_hasMut_both (R : List RegionVar) :
    (∀ τs : LLBC.TyList, (∀ ρ ∈ τs.allRegions, ρ ∈ R) → τs.hasBorrows = Bool.false → τs.hasMutBorrowsIn R = Bool.false) ∧
    (∀ s : LLBC.AdtSpec, (∀ ρ ∈ s.allRegions, ρ ∈ R) → s.hasBorrows = Bool.false → s.hasMutBorrowsIn R = Bool.false) ∧
    (∀ t : LLBC.Ty, (∀ ρ ∈ t.allRegions, ρ ∈ R) → t.hasBorrows = Bool.false → t.hasMutBorrowsIn R = Bool.false) := by
  let P1 : LLBC.TyList → Prop := fun τs =>
    (∀ ρ ∈ τs.allRegions, ρ ∈ R) → τs.hasBorrows = Bool.false → τs.hasMutBorrowsIn R = Bool.false
  let P2 : LLBC.AdtSpec → Prop := fun s =>
    (∀ ρ ∈ s.allRegions, ρ ∈ R) → s.hasBorrows = Bool.false → s.hasMutBorrowsIn R = Bool.false
  let P3 : LLBC.Ty → Prop := fun t =>
    (∀ ρ ∈ t.allRegions, ρ ∈ R) → t.hasBorrows = Bool.false → t.hasMutBorrowsIn R = Bool.false
  have c_nil : P1 .nil := fun _ _ => rfl
  have c_cons : ∀ (hd : LLBC.Ty) (tl : LLBC.TyList), P3 hd → P1 tl → P1 (.cons hd tl) :=
    fun _ _ ih_hd ih_tl hsub hnb => by
      simp only [LLBC.TyList.hasBorrows, Bool.or_eq_false_iff] at hnb
      simp only [LLBC.TyList.hasMutBorrowsIn, Bool.or_eq_false_iff]
      exact ⟨ih_hd (fun ρ hρ => hsub ρ (List.mem_append_left _ hρ)) hnb.1,
        ih_tl (fun ρ hρ => hsub ρ (List.mem_append_right _ hρ)) hnb.2⟩
  have c_adtMk : ∀ (n : LLBC.AdtName) (args : LLBC.TyList) (sz : Nat) (m : LLBC.ModelTy)
      (f : LLBC.AdtFlags) (rs : List LLBC.RegionVar) (bms : List (Option LLBC.ModelTy)),
      P1 args → P2 (.mk n args sz m f rs bms) :=
    fun n args sz m f rs bms ih_args hsub hnb => by
      change (LLBC.AdtSpec.mk n args sz m f rs bms).hasBorrows = Bool.false at hnb
      rw [LLBC.AdtSpec.hasBorrows_eq, Bool.or_eq_false_iff, Bool.not_eq_false', List.isEmpty_iff] at hnb
      dsimp only [LLBC.AdtSpec.regionArgs, LLBC.AdtSpec.typeArgs] at hnb
      rcases hnb with ⟨rfl, hargs⟩
      simp only [LLBC.AdtSpec.hasMutBorrowsIn, List.zip_nil_left, List.any_nil, Bool.false_or]
      exact ih_args (fun ρ hρ => hsub ρ (by simpa [LLBC.AdtSpec.allRegions] using hρ)) hargs
  have c_bool : P3 .bool := fun _ _ => rfl
  have c_int : P3 .int := fun _ _ => rfl
  have c_unit : P3 .unit := fun _ _ => rfl
  have c_ref : ∀ ρ τ, P3 τ → P3 (.ref ρ τ) := fun _ _ _ _ hnb => by simp [LLBC.Ty.hasBorrows] at hnb
  have c_refMut : ∀ ρ τ, P3 τ → P3 (.refMut ρ τ) := fun _ _ _ _ hnb => by simp [LLBC.Ty.hasBorrows] at hnb
  have c_pair : ∀ τ₀ τ₁, P3 τ₀ → P3 τ₁ → P3 (.pair τ₀ τ₁) :=
    fun _ _ ih₀ ih₁ hsub hnb => by
      simp only [LLBC.Ty.hasBorrows, Bool.or_eq_false_iff] at hnb
      simp only [LLBC.Ty.hasMutBorrowsIn, Bool.or_eq_false_iff]
      exact ⟨ih₀ (fun ρ hρ => hsub ρ (List.mem_append_left _ hρ)) hnb.1,
        ih₁ (fun ρ hρ => hsub ρ (List.mem_append_right _ hρ)) hnb.2⟩
  have c_sum : ∀ τ₀ τ₁, P3 τ₀ → P3 τ₁ → P3 (.sum τ₀ τ₁) :=
    fun _ _ ih₀ ih₁ hsub hnb => by
      simp only [LLBC.Ty.hasBorrows, Bool.or_eq_false_iff] at hnb
      simp only [LLBC.Ty.hasMutBorrowsIn, Bool.or_eq_false_iff]
      exact ⟨ih₀ (fun ρ hρ => hsub ρ (List.mem_append_left _ hρ)) hnb.1,
        ih₁ (fun ρ hρ => hsub ρ (List.mem_append_right _ hρ)) hnb.2⟩
  have c_rawPtr : ∀ τ, P3 τ → P3 (.rawPtr τ) := fun _ _ _ _ => rfl
  have c_unsafeCell : ∀ τ, P3 τ → P3 (.unsafeCell τ) := fun _ ih hsub hnb => ih hsub hnb
  have c_adt : ∀ s, P2 s → P3 (.adt s) := fun _ ih hsub hnb => ih hsub hnb
  exact ⟨@LLBC.TyList.rec P1 P2 P3 c_nil c_cons c_adtMk c_bool c_int c_unit c_pair c_sum c_ref c_refMut c_rawPtr c_unsafeCell c_adt,
    @LLBC.AdtSpec.rec P1 P2 P3 c_nil c_cons c_adtMk c_bool c_int c_unit c_pair c_sum c_ref c_refMut c_rawPtr c_unsafeCell c_adt,
    @LLBC.Ty.rec P1 P2 P3 c_nil c_cons c_adtMk c_bool c_int c_unit c_pair c_sum c_ref c_refMut c_rawPtr c_unsafeCell c_adt⟩

private theorem llbcTyList_allRegions_sub_hasMut
    {τs : LLBC.TyList} {R : List RegionVar}
    (hsub : ∀ ρ ∈ τs.allRegions, ρ ∈ R) (hnb : τs.hasBorrows = Bool.false) :
    τs.hasMutBorrowsIn R = Bool.false :=
  (llbcTyList_allRegions_sub_hasMut_both R).1 τs hsub hnb

theorem hasMutBorrows_false_of_hasBorrows_false :
    ∀ {τ : Ty}, τ.hasBorrows = Bool.false → τ.hasMutBorrows = Bool.false
  | .pair _ _, h | .sum _ _, h => by
    simp only [Ty.hasBorrows, Bool.or_eq_false_iff] at h
    simp [Ty.hasMutBorrows, hasMutBorrows_false_of_hasBorrows_false h.1,
      hasMutBorrows_false_of_hasBorrows_false h.2]
  | .unsafeCell _, h => by
    simp only [Ty.hasBorrows] at h
    simp [Ty.hasMutBorrows, hasMutBorrows_false_of_hasBorrows_false h]
  | .ref _ _, h | .refMut _ _, h => by simp [Ty.hasBorrows] at h
  | .adt (.mk _ args _ _ _ rs _), h => by
    simp only [Ty.hasBorrows, LLBC.AdtSpec.hasBorrows, Bool.or_eq_false_iff, Bool.not_eq_false',
      List.isEmpty_iff] at h
    rcases h with ⟨rfl, hargs⟩
    simp only [Ty.hasMutBorrows, LLBC.AdtSpec.hasMutBorrowsIn, List.zip_nil_left, List.any_nil, Bool.false_or]
    exact llbcTyList_allRegions_sub_hasMut (fun _ hρ => by simpa [LLBC.AdtSpec.allRegions] using hρ) hargs
  | .bool, _ | .int, _ | .unit, _ | .rawPtr _, _ => rfl

theorem tyHasBorrows_directMutDataTysAt_nil {r : RegionVar} :
    ∀ {τ : Ty}, τ.hasBorrows = Bool.false → τ.directMutDataTysAt r = []
  | .pair _ _, h => by
    simp only [Ty.hasBorrows, Bool.or_eq_false_iff] at h
    simp [Ty.directMutDataTysAt, tyHasBorrows_directMutDataTysAt_nil h.1,
      tyHasBorrows_directMutDataTysAt_nil h.2]
  | .refMut _ _, h => by simp [Ty.hasBorrows] at h
  | .bool, _ | .int, _ | .unit, _ | .rawPtr _, _ | .unsafeCell _, _ | .sum _ _, _
  | .ref _ _, _ | .adt _, _ => rfl

theorem tyHasBorrows_projMutDataTysAt_nil {r : RegionVar} :
    ∀ {τ : Ty}, τ.hasBorrows = Bool.false → τ.projMutDataTysAt r = []
  | .pair _ _, h => by
    simp only [Ty.hasBorrows, Bool.or_eq_false_iff] at h
    simp [Ty.projMutDataTysAt, tyHasBorrows_projMutDataTysAt_nil h.1,
      tyHasBorrows_projMutDataTysAt_nil h.2]
  | .sum _ _, h => by
    simp only [Ty.projMutDataTysAt, giveBackDataTy?_eq_none_of_hasBorrows_false [r] h]; rfl
  | .adt _, h => by
    simp only [Ty.projMutDataTysAt, giveBackDataTy?_eq_none_of_hasBorrows_false [r] h]; rfl
  | .bool, _ | .int, _ | .unit, _ | .rawPtr _, _ | .unsafeCell _, _ | .ref _ _, _ | .refMut _ _, _ => rfl

theorem tyHasBorrows_mutBorrowDataTysAt_nil {r : RegionVar} {τ : Ty}
    (h : τ.hasBorrows = Bool.false) : τ.mutBorrowDataTysAt r = [] := by
  simp [Ty.mutBorrowDataTysAt, tyHasBorrows_directMutDataTysAt_nil h,
    tyHasBorrows_projMutDataTysAt_nil h]

theorem llbcLoansAt_map_eraseTyData {r : RegionVar} {τ : Ty} {v_llbc : LLBC.Val} {hv : DataVal}
    (htm : TyMatchesLLBC τ v_llbc hv) :
    (llbcLoansAt r τ v_llbc).map (fun p => eraseTyData p.2) = τ.directMutDataTysAt r := by
  induction htm with
  | @plain τ₀ v₀ _ hnb _ =>
    rw [llbcLoansAt_eq_nil_of_hasBorrows_false hnb, List.map_nil, tyHasBorrows_directMutDataTysAt_nil hnb]
  | pair _ _ ih₀ ih₁ =>
    simp [llbcLoansAt, Ty.directMutDataTysAt, List.map_append, ih₀, ih₁]
  | @«mut» ρ₀ τ₀ _ _ _ _ _ | @mutProj ρ₀ τ₀ _ _ _ _ _ _ =>
    by_cases hr : ρ₀ == r <;> simp [llbcLoansAt, Ty.directMutDataTysAt, hr]
  | shr _ | shrProj _ _ _ | left _ _ _ | right _ _ _ | adt _ _ _ _ => rfl

theorem llbcMutProjSlotsAt_map_giveBackDataTy {r : RegionVar} {τ : Ty} {v_llbc : LLBC.Val} {hv : DataVal}
    (htm : TyMatchesLLBC τ v_llbc hv) :
    (llbcMutProjSlotsAt r τ v_llbc).map (fun p => giveBackDataTy [r] p.1) = τ.projMutDataTysAt r := by
  induction htm with
  | @plain τ₀ v₀ _ hnb _ =>
    rw [llbcMutProjSlotsAt_eq_nil_of_hasProjTy_false v₀ (Ty.hasProjTy_eq_false_of_hasBorrows_false hnb),
      List.map_nil, tyHasBorrows_projMutDataTysAt_nil hnb]
  | pair _ _ ih₀ ih₁ =>
    simp [llbcMutProjSlotsAt, Ty.projMutDataTysAt, List.map_append, ih₀, ih₁]
  | @left τ₀ τ₁ v₀ τ₁_l _ _ _ _ | @right τ₀ τ₁ v₀ τ₁_l _ _ _ _ =>
    simp only [llbcMutProjSlotsAt, Ty.projMutDataTysAt, Ty.hasBorrows]
    by_cases hbor : (τ₀.hasBorrows || τ₁.hasBorrows) = Bool.true
    · simp only [hbor, Bool.true_and]
      cases hgb : giveBackDataTy? [r] (.sum τ₀ τ₁) <;> simp [hgb, giveBackDataTy]
    · have hnb : (τ₀.sum τ₁).hasBorrows = Bool.false := Bool.eq_false_iff.mpr hbor
      have hbf : (τ₀.hasBorrows || τ₁.hasBorrows) = Bool.false := hnb
      simp [hbf, giveBackDataTy?_eq_none_of_hasBorrows_false [r] hnb]
  | @adt s _ _ _ _ hbor _ _ _ =>
    simp only [llbcMutProjSlotsAt, Ty.projMutDataTysAt, hbor, Bool.true_and]
    cases hgb : giveBackDataTy? [r] (.adt s) <;> simp [hgb, giveBackDataTy]
  | «mut» _ _ | shr _ | mutProj _ _ _ | shrProj _ _ _ => rfl

private theorem combinePairBackTy_some_isSome (acc : Option DataTy) (d : DataTy) :
    (combinePairBackTy acc (some d)).isSome = Bool.true := by
  cases acc <;> rfl

private theorem foldl_combinePairBackTy_range_eq_zip
    (R : List RegionVar) (name : LLBC.AdtName)
    (rs : List RegionVar) (bms : List (Option LLBC.ModelTy)) :
    (List.range rs.length).foldl
      (fun acc idx =>
        match rs[idx]?, bms[idx]? with
        | some ρ, some (some m) =>
          if R.contains ρ then combinePairBackTy acc (some (modelTyToBackDataTy name m)) else acc
        | _, _ => acc)
      none =
    (rs.zip bms).foldl
      (fun acc (ρ, bm) =>
        match bm with
        | some m => if R.contains ρ then combinePairBackTy acc (some (modelTyToBackDataTy name m)) else acc
        | none => acc)
      none := by
  let stepIdx (acc : Option DataTy) (idx : Nat) : Option DataTy :=
    match rs[idx]?, bms[idx]? with
    | some ρ, some (some m) =>
      if R.contains ρ then combinePairBackTy acc (some (modelTyToBackDataTy name m)) else acc
    | _, _ => acc
  let stepZip (acc : Option DataTy) (p : RegionVar × Option LLBC.ModelTy) : Option DataTy :=
    match p.2 with
    | some m => if R.contains p.1 then combinePairBackTy acc (some (modelTyToBackDataTy name m)) else acc
    | none => acc
  have hprefix : ∀ (n : Nat) (init : Option DataTy), n ≤ min rs.length bms.length →
      (List.range n).foldl stepIdx init = ((rs.zip bms).take n).foldl stepZip init := by
    intro n
    induction n with
    | zero => intro init _; simp
    | succ n ih =>
      intro init hn
      have hn' : n ≤ min rs.length bms.length := Nat.le_of_succ_le hn
      have hnr : n < rs.length := Nat.lt_of_lt_of_le (Nat.lt_succ_self n) (Nat.le_trans hn (Nat.min_le_left _ _))
      have hnb : n < bms.length := Nat.lt_of_lt_of_le (Nat.lt_succ_self n) (Nat.le_trans hn (Nat.min_le_right _ _))
      have hnz : n < (rs.zip bms).length := by simp [List.length_zip]; omega
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
        List.take_succ_eq_append_getElem hnz, List.foldl_append, List.foldl_cons, List.foldl_nil,
        ih init hn']
      simp only [stepIdx, stepZip, hnr, getElem?_pos, hnb, List.getElem_zip]
      cases bms[n] <;> rfl
  have hnoop : ∀ (a b : Nat) (init : Option DataTy), min rs.length bms.length ≤ a →
      (List.range a).foldl stepIdx init = (List.range (a + b)).foldl stepIdx init := by
    intro a b
    induction b generalizing a with
    | zero => intro init _; rfl
    | succ b ih =>
      intro init ha
      have ha1 : min rs.length bms.length ≤ a + 1 := Nat.le_trans ha (Nat.le_succ _)
      have hstep : stepIdx ((List.range a).foldl stepIdx init) a = (List.range a).foldl stepIdx init := by
        dsimp only [stepIdx]
        by_cases h_ge_r : rs.length ≤ a
        · rw [List.getElem?_eq_none h_ge_r]
        · have h_ge_b : bms.length ≤ a := by omega
          rw [List.getElem?_eq_none h_ge_b]
          cases rs[a]? <;> rfl
      rw [show a + (b + 1) = (a + 1) + b by omega, ← ih (a + 1) init ha1, List.range_succ,
        List.foldl_append, List.foldl_cons, List.foldl_nil, hstep]
  by_cases hle : rs.length ≤ bms.length
  · have htake : (rs.zip bms).take rs.length = rs.zip bms :=
      List.take_of_length_le (by simp [List.length_zip]; omega)
    rw [← htake]; exact hprefix rs.length none (by omega)
  · have hlt : bms.length < rs.length := Nat.lt_of_not_le hle
    have hadd : bms.length + (rs.length - bms.length) = rs.length := Nat.add_sub_cancel' (Nat.le_of_lt hlt)
    have htake : (rs.zip bms).take bms.length = rs.zip bms :=
      List.take_of_length_le (by simp [List.length_zip]; omega)
    have h1 := hnoop bms.length (rs.length - bms.length) none (by omega)
    rw [hadd] at h1
    change (List.range rs.length).foldl stepIdx none = (rs.zip bms).foldl stepZip none
    rw [← h1, hprefix bms.length none (by omega), htake]

private theorem foldl_filter_eq_foldl_skip {α β : Type} (l : List α) (p : α → Bool)
    (f : β → α → β) (init : β) (hskip : ∀ acc x, p x = Bool.false → f acc x = acc) :
    (l.filter p).foldl f init = l.foldl f init := by
  induction l generalizing init with
  | nil => rfl
  | cons x l ih =>
    rw [List.filter_cons]
    by_cases hx : p x = Bool.true
    · simp only [hx, ↓reduceIte, List.foldl_cons]; exact ih (f init x)
    · have hxf : p x = Bool.false := Bool.eq_false_iff.mpr hx
      simp only [hxf, Bool.false_eq_true, ↓reduceIte]
      rw [List.foldl_cons, hskip init x hxf]; exact ih init

private theorem adtMutBackIdxs_foldl_eq_none_iff (R : List RegionVar) (s : LLBC.AdtSpec) :
    (s.regionArgs.zip s.regionBackModels).foldl
      (fun acc (ρ, bm) =>
        match bm with
        | some m => if R.contains ρ then combinePairBackTy acc (some (modelTyToBackDataTy s.name m)) else acc
        | none => acc)
      none = none ↔ (adtMutBackIdxs R s).isEmpty = Bool.true := by
  rw [← foldl_combinePairBackTy_range_eq_zip R s.name s.regionArgs s.regionBackModels]
  let stepIdx (acc : Option DataTy) (idx : Nat) : Option DataTy :=
    match s.regionArgs[idx]?, s.regionBackModels[idx]? with
    | some ρ, some (some m) =>
      if R.contains ρ then combinePairBackTy acc (some (modelTyToBackDataTy s.name m)) else acc
    | _, _ => acc
  let p (idx : Nat) : Bool :=
    match s.regionArgs[idx]?, s.regionBackModels[idx]? with
    | some ρ, some (some _) => R.contains ρ
    | _, _ => Bool.false
  have hfilt : (List.range s.regionArgs.length).foldl stepIdx none =
      (adtMutBackIdxs R s).foldl stepIdx none := by
    rw [adtMutBackIdxs]
    exact (foldl_filter_eq_foldl_skip _ p stepIdx none (fun acc idx hfalse => by
      dsimp only [stepIdx, p] at hfalse ⊢
      cases h1 : s.regionArgs[idx]?
      · rfl
      · cases h2 : s.regionBackModels[idx]?
        · rfl
        · rename_i bm; cases bm
          · rfl
          · simp [h1, h2] at hfalse ⊢; simp [hfalse])).symm
  change (List.range s.regionArgs.length).foldl stepIdx none = none ↔ _
  rw [hfilt]
  have hnonempty : ∀ (xs : List Nat) (acc : Option DataTy), xs ≠ [] →
      (∀ idx ∈ xs, p idx = Bool.true) →
      (xs.foldl stepIdx acc).isSome = Bool.true := by
    intro xs acc hne hp
    induction xs generalizing acc with
    | nil => exact absurd rfl hne
    | cons idx xs ih =>
      have h1 : p idx = Bool.true := hp idx (.head _)
      have hstep_some : (stepIdx acc idx).isSome = Bool.true := by
        dsimp only [stepIdx, p] at h1 ⊢
        cases h_r : s.regionArgs[idx]? with
        | none => simp [h_r] at h1
        | some ρ =>
          cases h_b : s.regionBackModels[idx]? with
          | none => simp [h_r, h_b] at h1
          | some bm =>
            cases bm with
            | none => simp [h_r, h_b] at h1
            | some m =>
              simp only [h_r, h_b] at h1
              simp only [h1, ↓reduceIte]
              exact combinePairBackTy_some_isSome acc _
      cases xs with
      | nil => exact hstep_some
      | cons _ _ => exact ih (stepIdx acc idx) (by nofun) (fun j hj => hp j (.tail _ hj))
  constructor
  · intro hnone
    cases he : (adtMutBackIdxs R s).isEmpty
    · exfalso
      have hne : adtMutBackIdxs R s ≠ [] := fun hem => by simp [hem] at he
      have hs := hnonempty (adtMutBackIdxs R s) none hne
        (fun idx hidx => by simp only [adtMutBackIdxs, List.mem_filter] at hidx; exact hidx.2)
      rw [hnone] at hs; simp at hs
    · rfl
  · intro he
    rw [List.isEmpty_iff.mp he]; rfl

private theorem peelAdtGB_nil (gb : DataVal) : peelAdtGB [] gb = none := rfl

private theorem peelAdtGB_singleton (i : Nat) (gb : DataVal) :
    peelAdtGB [i] gb = some [(i, gb)] := rfl

private theorem peelAdtGB_append_snoc_pair {xs : List Nat} (hne : xs ≠ []) (i : Nat)
    (gb₀ gb₁ : DataVal) :
    peelAdtGB (xs ++ [i]) (.pair gb₀ gb₁) =
      (peelAdtGB xs gb₀).map (fun l => l ++ [(i, gb₁)]) := by
  cases xs with
  | nil => contradiction
  | cons a l =>
    dsimp only [peelAdtGB]
    have hrev_cons : ((a :: l) ++ [i]).reverse = i :: (a :: l).reverse := by simp
    rw [hrev_cons]
    cases hrv : (a :: l).reverse with
    | nil => simp at hrv
    | cons _ _ => rfl

private theorem peelAdtGB_append_snoc_of_ne_pair {xs : List Nat} (hne : xs ≠ []) (i : Nat)
    {gb : DataVal} (hnp : ∀ a b, gb ≠ .pair a b) :
    peelAdtGB (xs ++ [i]) gb = none := by
  cases xs with
  | nil => contradiction
  | cons a l =>
    dsimp only [peelAdtGB]
    have hrev_cons : ((a :: l) ++ [i]).reverse = i :: (a :: l).reverse := by simp
    rw [hrev_cons]
    cases hrv : (a :: l).reverse with
    | nil => simp at hrv
    | cons _ _ =>
      cases gb with
      | pair _ _ => exact False.elim (hnp _ _ rfl)
      | _ => rfl

private theorem peelAdtGB_mem_fst :
    ∀ {idxs_rev : List Nat} {idxs : List Nat} {gb : DataVal} {pairs : List (Nat × DataVal)},
      idxs.reverse = idxs_rev →
      peelAdtGB idxs gb = some pairs → ∀ p ∈ pairs, p.1 ∈ idxs
  | [], idxs, gb, pairs, hrev, h => by
    have he : idxs = [] := List.reverse_eq_nil_iff.mp hrev
    subst he; simp [peelAdtGB_nil] at h
  | [idx], idxs, gb, pairs, hrev, h => by
    have he : idxs = [idx] := by
      have := congrArg List.reverse hrev
      simpa using this
    subst he; simp only [peelAdtGB_singleton, Option.some.injEq] at h; subst h
    intro p hp; simp only [List.mem_singleton] at hp; subst hp; exact .head _
  | idx :: idx' :: rest, idxs, gb, pairs, hrev, h => by
    have he : idxs = (idx' :: rest).reverse ++ [idx] := by
      have := congrArg List.reverse hrev
      simpa using this
    subst he
    have hne : (idx' :: rest).reverse ≠ [] := by simp
    cases gb with
    | pair gb₀ gb₁ =>
      rw [peelAdtGB_append_snoc_pair hne] at h
      simp only [Option.map_eq_some_iff] at h
      obtain ⟨pairs₀, hp, rfl⟩ := h
      intro p hm
      rcases List.mem_append.mp hm with hm₀ | hm₁
      · exact List.mem_append_left _ (peelAdtGB_mem_fst rfl hp p hm₀)
      · simp only [List.mem_singleton] at hm₁; subst hm₁; exact List.mem_append_right _ (.head _)
    | _ =>
      rw [peelAdtGB_append_snoc_of_ne_pair hne _ (fun _ _ => by nofun)] at h
      simp at h

private theorem peelAdtGB_hasTy {s : LLBC.AdtSpec} {R : List RegionVar}
    {idxs_rev : List Nat} {idxs : List Nat} {gb : DataVal} {pairs : List (Nat × DataVal)}
    (hrev : idxs.reverse = idxs_rev)
    (hpeel : peelAdtGB idxs gb = some pairs)
    (hty : ∀ p ∈ pairs, ∃ m, s.regionBackModels[p.1]? = some (some m) ∧
      DataValHasTy p.2 (modelTyToBackDataTy s.name m))
    (hall : ∀ idx ∈ idxs, ∃ ρ m, s.regionArgs[idx]? = some ρ ∧
      s.regionBackModels[idx]? = some (some m) ∧ R.contains ρ = Bool.true) :
    let step := fun a idx =>
      match s.regionArgs[idx]?, s.regionBackModels[idx]? with
      | some ρ, some (some m) =>
        if R.contains ρ then combinePairBackTy a (some (modelTyToBackDataTy s.name m)) else a
      | _, _ => a
    ∃ d, (idxs.foldl step none) = some d ∧ DataValHasTy gb d := by
  induction idxs_rev generalizing idxs gb pairs with
  | nil =>
    have he : idxs = [] := List.reverse_eq_nil_iff.mp hrev
    subst he; simp [peelAdtGB_nil] at hpeel
  | cons idx rest ih =>
    intro step
    cases rest with
    | nil =>
      have he : idxs = [idx] := by
        have := congrArg List.reverse hrev
        simpa using this
      subst he; simp only [peelAdtGB_singleton, Option.some.injEq] at hpeel; subst hpeel
      obtain ⟨m, hm, hd⟩ := hty (idx, gb) (.head _)
      obtain ⟨ρ, m', hρ, hm', hR⟩ := hall idx (.head _)
      rw [hm] at hm'; cases hm'
      refine ⟨modelTyToBackDataTy s.name m, ?_, hd⟩
      simp [step, hρ, hm, combinePairBackTy, List.contains_iff_mem.mp hR]
    | cons idx' rest' =>
      have he : idxs = (idx' :: rest').reverse ++ [idx] := by
        have := congrArg List.reverse hrev
        simpa using this
      subst he
      have hne : (idx' :: rest').reverse ≠ [] := by simp
      cases gb with
      | pair gb₀ gb₁ =>
        rw [peelAdtGB_append_snoc_pair hne] at hpeel
        simp only [Option.map_eq_some_iff] at hpeel
        obtain ⟨pairs₀, hp, rfl⟩ := hpeel
        obtain ⟨d₀, hfold₀, hd₀⟩ := ih (List.reverse_reverse _) hp
          (fun p hm => hty p (List.mem_append_left _ hm))
          (fun j hj => hall j (List.mem_append_left _ hj))
        obtain ⟨m, hm, hd₁⟩ := hty (idx, gb₁) (List.mem_append_right _ (.head _))
        obtain ⟨ρ, m', hρ, hm', hR⟩ := hall idx (List.mem_append_right _ (.head _))
        rw [hm] at hm'; cases hm'
        refine ⟨.pair d₀ (modelTyToBackDataTy s.name m), ?_, .pair hd₀ hd₁⟩
        rw [List.foldl_append, List.foldl_cons, List.foldl_nil, hfold₀]
        simp [step, hρ, hm, combinePairBackTy, List.contains_iff_mem.mp hR]
      | _ =>
        rw [peelAdtGB_append_snoc_of_ne_pair hne _ (fun _ _ => by nofun)] at hpeel
        simp at hpeel

theorem ProjResMut.extract_dataValHasTy {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] (γt : LLBC.ThreadId) (R : List RegionVar)
    (τ : Ty) (v_llbc : LLBC.Val) (gb : DataVal) :
    ProjResMut (GF := GF) γt R τ v_llbc gb ⊢ ⌜DataValHasTy gb (giveBackDataTy R τ)⌝ := by
  induction τ generalizing v_llbc gb with
  | bool | int | unit | rawPtr _ | unsafeCell _ | ref _ _ =>
    dsimp only [ProjResMut, giveBackDataTy, giveBackDataTy?]
    iintro %heq; subst heq; ipureintro; exact .litUnit
  | refMut ρ τ₀ ih =>
    dsimp only [ProjResMut, giveBackDataTy, giveBackDataTy?]
    by_cases hR : R.contains ρ = Bool.true
    · simp only [hR, ↓reduceIte]
      cases v_llbc with
      | borrowMut ℓ_pl _ =>
        dsimp only
        by_cases hbor : τ₀.hasBorrows = Bool.true
        · simp only [hbor, ↓reduceIte]
          iintro ⟨%v_in_llbc, %shr_in, _, _, ⟨%hm, _⟩⟩
          ipureintro; exact hm.valHasType
        · have hnb : τ₀.hasBorrows = Bool.false := Bool.eq_false_iff.mpr hbor
          simp only [hnb, Bool.false_eq_true, ↓reduceIte]
          iintro ⟨%v_in_llbc, ⟨_, %hp⟩, _⟩
          ipureintro; exact hp.valHasType
      | _ => exact BI.false_elim
    · have hRf : R.contains ρ = Bool.false := Bool.eq_false_iff.mpr hR
      simp only [hRf, Bool.false_eq_true, ↓reduceIte]
      cases ho : giveBackDataTy? R τ₀ with
      | none =>
        simp only [Option.getD_none]
        iintro %heq; subst heq; ipureintro; exact .litUnit
      | some _ =>
        cases v_llbc with
        | borrowMut _ v_snap =>
          iintro H; ihave %hd := ih v_snap gb $$ H
          ipureintro; simpa [giveBackDataTy, ho] using hd
        | _ => exact BI.false_elim
  | pair τ₀ τ₁ ih₀ ih₁ =>
    dsimp only [ProjResMut, giveBackDataTy, giveBackDataTy?]
    cases ho₀ : giveBackDataTy? R τ₀ <;> cases ho₁ : giveBackDataTy? R τ₁
    · simp only [combinePairBackTy, Option.getD_none]
      iintro %heq; subst heq; ipureintro; exact .litUnit
    · simp only [combinePairBackTy, Option.getD_some]
      cases v_llbc with
      | pair v₀ v₁ =>
        iintro H; ihave %hd := ih₁ v₁ gb $$ H
        ipureintro; simpa [giveBackDataTy, ho₁] using hd
      | _ => exact BI.false_elim
    · simp only [combinePairBackTy, Option.getD_some]
      cases v_llbc with
      | pair v₀ v₁ =>
        iintro H; ihave %hd := ih₀ v₀ gb $$ H
        ipureintro; simpa [giveBackDataTy, ho₀] using hd
      | _ => exact BI.false_elim
    · simp only [combinePairBackTy, Option.getD_some]
      cases v_llbc with
      | pair v₀ v₁ =>
        cases gb with
        | pair gb₀ gb₁ =>
          iintro ⟨H₀, H₁⟩
          ihave %hd₀ := ih₀ v₀ gb₀ $$ H₀
          ihave %hd₁ := ih₁ v₁ gb₁ $$ H₁
          ipureintro
          exact .pair (by simpa [giveBackDataTy, ho₀] using hd₀)
            (by simpa [giveBackDataTy, ho₁] using hd₁)
        | _ => exact BI.false_elim
      | _ => exact BI.false_elim
  | sum τ₀ τ₁ ih₀ ih₁ =>
    dsimp only [ProjResMut, giveBackDataTy, giveBackDataTy?]
    cases ho₀ : giveBackDataTy? R τ₀ <;> cases ho₁ : giveBackDataTy? R τ₁
    · simp only [Option.getD_none]
      iintro %heq; subst heq; ipureintro; exact .litUnit
    all_goals
      simp only [Option.getD_some, Option.getD_none]
      cases v_llbc with
      | left v₀ _ =>
        cases gb with
        | inl gb₀ =>
          iintro H; ihave %hd := ih₀ v₀ gb₀ $$ H
          ipureintro; exact .inl (by simpa [giveBackDataTy, ho₀] using hd)
        | _ => exact BI.false_elim
      | right v₁ _ =>
        cases gb with
        | inr gb₁ =>
          iintro H; ihave %hd := ih₁ v₁ gb₁ $$ H
          ipureintro; exact .inr (by simpa [giveBackDataTy, ho₁] using hd)
        | _ => exact BI.false_elim
      | _ => exact BI.false_elim
  | adt s =>
    dsimp only [ProjResMut, giveBackDataTy, giveBackDataTy?]
    cases he : (adtMutBackIdxs R s).isEmpty && (giveBackDataTyList? R s.typeArgs).isNone
    · simp only [Bool.false_eq_true, ↓reduceIte]
      cases hnone : (giveBackDataTyList? R s.typeArgs).isNone
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact BI.false_elim
      · simp only [↓reduceIte]
        have hnone_eq : giveBackDataTyList? R s.typeArgs = none := Option.isNone_iff_eq_none.mp hnone
        have hpeel : ∀ {s_llbc : LLBC.AdtSpec} (entry : LLBC.Iris.SemAdtEntry hlc GF s_llbc)
            (key : LLBC.ModelVal),
            LLBC.AdtSpec.EqUpToRegions s_llbc s →
            adtMutProjList (GF := GF) γt R s entry key gb ⊢
              ⌜DataValHasTy gb ((combineAdtBackTys R s).getD .unit)⌝ := by
          intro s_llbc entry key heq_s
          dsimp only [adtMutProjList]
          cases hp : peelAdtGB (adtMutBackIdxs R s) gb with
          | none => exact BI.false_elim
          | some pairs =>
            have hidx_all : ∀ idx ∈ adtMutBackIdxs R s,
                ∃ ρ m, s.regionArgs[idx]? = some ρ ∧
                  s.regionBackModels[idx]? = some (some m) ∧ R.contains ρ = Bool.true := by
              intro idx hidx
              simp only [adtMutBackIdxs, List.mem_filter] at hidx
              have h2 := hidx.2
              cases hρ : s.regionArgs[idx]? <;> cases hbm : s.regionBackModels[idx]?
              · simp [hρ, hbm] at h2
              · simp [hρ, hbm] at h2
              · simp [hρ, hbm] at h2
              · rename_i ρ bm; cases bm with
                | none => simp [hρ, hbm] at h2
                | some m => simp only [hρ, hbm] at h2; exact ⟨ρ, m, rfl, rfl, h2⟩
            have hpairs_ty : ([∗list] p ∈ pairs, entry.adtProj p.1 γt key p.2) ⊢
                ⌜∀ p ∈ pairs, ∃ m, s.regionBackModels[p.1]? = some (some m) ∧
                  DataValHasTy p.2 (modelTyToBackDataTy s.name m)⌝ := by
              have hpmem : ∀ p ∈ pairs, p.1 ∈ adtMutBackIdxs R s :=
                fun p hm => peelAdtGB_mem_fst rfl hp p hm
              clear hp
              induction pairs with
              | nil => iintro _; ipureintro; nofun
              | cons p ps ih =>
                iintro ⟨Hp, Hps⟩
                ihave %hty := entry.hProjTy p.1 key p.2 γt $$ Hp
                ihave %htl := ih (fun q hq => hpmem q (.tail _ hq)) $$ Hps
                ipureintro
                intro q hq
                rcases List.mem_cons.mp hq with rfl | htl_m
                · obtain ⟨ρ, m, _, hbm, _⟩ := hidx_all q.1 (hpmem q (.head _))
                  rw [heq_s.name_eq, heq_s.regionBackModels_eq, hbm] at hty
                  exact ⟨m, hbm, hty⟩
                · exact htl q htl_m
            iintro Hlist
            ihave %hpairs := hpairs_ty $$ Hlist
            ipureintro
            obtain ⟨d, hfold, hd⟩ := peelAdtGB_hasTy rfl hp hpairs hidx_all
            let stepIdx := fun (acc : Option DataTy) (idx : Nat) =>
              match s.regionArgs[idx]?, s.regionBackModels[idx]? with
              | some ρ, some (some m) =>
                if R.contains ρ then combinePairBackTy acc (some (modelTyToBackDataTy s.name m)) else acc
              | _, _ => acc
            have hskip : ∀ acc idx,
                (match s.regionArgs[idx]?, s.regionBackModels[idx]? with
                  | some ρ, some (some _) => R.contains ρ
                  | _, _ => Bool.false) = Bool.false →
                stepIdx acc idx = acc := by
              intro acc idx hfalse
              dsimp only [stepIdx]
              cases h1 : s.regionArgs[idx]?
              · rfl
              · cases h2 : s.regionBackModels[idx]?
                · rfl
                · rename_i ρ bm; cases bm
                  · rfl
                  · simp only [h1, h2] at hfalse ⊢
                    simp only [hfalse, Bool.false_eq_true, ↓reduceIte]
            have hfold' : (List.range s.regionArgs.length).foldl stepIdx none = some d := by
              rw [← foldl_filter_eq_foldl_skip _ _ stepIdx none hskip]
              exact hfold
            have hreg_eq : (s.regionArgs.zip s.regionBackModels).foldl
                (fun acc (ρ, bm) => match bm with
                  | some m => if R.contains ρ then combinePairBackTy acc (some (modelTyToBackDataTy s.name m)) else acc
                  | none => acc) none = some d := by
              rw [← foldl_combinePairBackTy_range_eq_zip R s.name s.regionArgs s.regionBackModels]
              exact hfold'
            have hcomb : combineAdtBackTys R s = some d := by
              rcases s with ⟨n, args, sz, m, f, rs, bms⟩
              dsimp only [combineAdtBackTys]
              dsimp only [LLBC.AdtSpec.regionArgs, LLBC.AdtSpec.regionBackModels,
                LLBC.AdtSpec.name, LLBC.AdtSpec.typeArgs] at hreg_eq hnone_eq
              erw [hreg_eq, hnone_eq]; rfl
            rw [hcomb]; exact hd
        cases v_llbc with
        | adt s_llbc mv ownAux _ =>
          iintro ⟨%heq_s, Hlist⟩
          iapply hpeel _ _ heq_s $$ Hlist
        | adtShr s_llbc mv shrAux =>
          iintro ⟨%heq_s, Hlist⟩
          iapply hpeel _ _ heq_s $$ Hlist
        | _ => exact BI.false_elim
    · simp only [↓reduceIte]
      simp only [Bool.and_eq_true] at he
      have hreg := (adtMutBackIdxs_foldl_eq_none_iff R s).mpr he.1
      have hnone_eq : giveBackDataTyList? R s.typeArgs = none := Option.isNone_iff_eq_none.mp he.2
      have hcomb : combineAdtBackTys R s = none := by
        rcases s with ⟨n, args, sz, m, f, rs, bms⟩
        dsimp only [combineAdtBackTys]
        dsimp only [LLBC.AdtSpec.regionArgs, LLBC.AdtSpec.regionBackModels,
          LLBC.AdtSpec.name, LLBC.AdtSpec.typeArgs] at hreg hnone_eq
        erw [hreg, hnone_eq]; rfl
      iintro %heq; subst heq; ipureintro; rw [hcomb]; exact .litUnit

theorem concreteProjMut_extract_dataValHasTy {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] (γt : LLBC.ThreadId) (r : RegionVar)
    (ps : List (Ty × LLBC.Val)) (hvs : List DataVal) :
    concreteProjMut (GF := GF) γt r ps hvs ⊢
      concreteProjMut γt r ps hvs ∗
        ⌜List.Forall₂ DataValHasTy hvs (ps.map fun p => giveBackDataTy [r] p.1)⌝ := by
  induction ps generalizing hvs with
  | nil =>
    cases hvs with
    | nil =>
      iintro H
      isplitl [H]; · iexact H
      · ipureintro; exact .nil
    | cons _ _ => exact BI.false_elim
  | cons p ps ih =>
    cases hvs with
    | nil => exact BI.false_elim
    | cons hv hvs =>
      dsimp only [concreteProjMut, List.map_cons]
      iintro ⟨H0, Htl⟩
      ihave %hd := ProjResMut.extract_dataValHasTy γt [r] p.1 p.2 hv $$ H0
      icases ih hvs $$ Htl with ⟨Htl', %hfa⟩
      isplitl [H0 Htl']
      · isplitl [H0]; · iexact H0
        · iexact Htl'
      · ipureintro; exact .cons hd hfa

theorem adtShrBackIdxs_eq_nil_of_hasShrBorrows_false {R : List RegionVar} {s : LLBC.AdtSpec}
    (h : s.hasShrBorrows = Bool.false) : adtShrBackIdxs R s = [] := by
  rw [adtShrBackIdxs, List.filter_eq_nil_iff]
  intro idx hidx
  cases hr : s.regionArgs[idx]?
  · simp
  · cases hb : s.regionBackModels[idx]?
    · simp
    · rename_i bm; cases bm
      · exfalso
        have hmem := List.mem_of_getElem? hb
        rw [LLBC.AdtSpec.hasShrBorrows_eq, Bool.or_eq_false_iff] at h
        have hf := List.any_eq_false.mp h.1 none hmem
        simp at hf
      · simp

theorem concreteProjShr_emp_of_hasShrBorrows_false {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] (γt : LLBC.ThreadId) (r : RegionVar)
    {τ : Ty} (v_llbc : LLBC.Val) (h : τ.hasShrBorrows = Bool.false) :
    (emp : IProp GF) ⊢ concreteProjShr γt r (adtShrSlotsAt r τ v_llbc) := by
  induction τ generalizing v_llbc with
  | bool | int | unit | rawPtr _ | unsafeCell _ | ref _ _ | refMut _ _ =>
    cases v_llbc <;> dsimp only [adtShrSlotsAt, concreteProjShr] <;> exact BI.pure_intro trivial
  | pair τ₀ τ₁ ih₀ ih₁ =>
    simp only [Ty.hasShrBorrows, Bool.or_eq_false_iff] at h
    cases v_llbc with
    | pair v₀ v₁ =>
      dsimp only [adtShrSlotsAt]
      exact (BI.emp_sep (P := (emp : IProp GF))).mpr.trans
        ((BI.sep_mono (ih₀ v₀ h.1) (ih₁ v₁ h.2)).trans
          (concreteProjShr_append (adtShrSlotsAt r τ₀ v₀) (adtShrSlotsAt r τ₁ v₁)).mpr)
    | _ => dsimp only [adtShrSlotsAt, concreteProjShr]; exact BI.pure_intro trivial
  | sum τ₀ τ₁ ih₀ ih₁ =>
    simp only [Ty.hasShrBorrows, Bool.or_eq_false_iff] at h
    cases v_llbc with
    | left v₀ _ => dsimp only [adtShrSlotsAt]; exact ih₀ v₀ h.1
    | right v₁ _ => dsimp only [adtShrSlotsAt]; exact ih₁ v₁ h.2
    | _ => dsimp only [adtShrSlotsAt, concreteProjShr]; exact BI.pure_intro trivial
  | adt s =>
    dsimp only [adtShrSlotsAt]
    by_cases hc : (s.hasBorrows && s.containsRegion r) = Bool.true
    · simp only [hc, ↓reduceIte, concreteProjShr, ProjResShr_adt]
      have hem : (adtShrBackIdxs [r] s).isEmpty = Bool.true := by
        rw [List.isEmpty_iff]; exact adtShrBackIdxs_eq_nil_of_hasShrBorrows_false h
      simp only [hem, ↓reduceIte]
      iintro H
      isplitl [H]; · iexact H
      · ipureintro; trivial
    · have hcf : (s.hasBorrows && s.containsRegion r) = Bool.false := Bool.eq_false_iff.mpr hc
      simp only [hcf, Bool.false_eq_true, ↓reduceIte, concreteProjShr]
      exact BI.pure_intro trivial

theorem concreteProjShr_flatMap_emp_of_all_hasShrBorrows_false {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] (γt : LLBC.ThreadId) (r : RegionVar)
    {params : List (Var × Ty)} {vs : List LLBC.Val}
    (h : params.any (fun p => p.2.hasShrBorrows) = Bool.false) :
    (emp : IProp GF) ⊢
      concreteProjShr γt r ((params.zip vs).flatMap fun q => adtShrSlotsAt r q.1.2 q.2) := by
  induction params generalizing vs with
  | nil => simp [List.zip_nil_left, concreteProjShr]; exact BI.pure_intro trivial
  | cons p ps ih =>
    cases vs with
    | nil => simp [List.zip_nil_right, concreteProjShr]; exact BI.pure_intro trivial
    | cons v vs =>
      simp only [List.any_cons, Bool.or_eq_false_iff] at h
      simp only [List.zip_cons_cons, List.flatMap_cons]
      iintro H
      ihave H0 := concreteProjShr_emp_of_hasShrBorrows_false γt r v h.1 $$ H
      ihave H1 := ih h.2 (vs := vs) $$ []
      · ipureintro; trivial
      · iapply (concreteProjShr_append _ _).mpr; iframe H0 H1

theorem val_counts_zero_of_containsLoan_false {ℓ : Loan} {w : Val}
    (hw : w.containsLoan ℓ = Bool.false) :
    w.countLoanMut ℓ = 0 ∧ w.countLoanShr ℓ = 0 ∧ w.countBorrowMut ℓ = 0 ∧ w.countBorrowShrRes ℓ = 0 := by
  induction w with
  | lit _ | rawPtr _ _ _ | sym _ _ | symB _ _ | bot _ | ignored _ =>
    simp [Val.countLoanMut, Val.countLoanShr, Val.countBorrowMut, Val.countBorrowShrRes]
  | left u _ ih | right u _ ih =>
    simpa [Val.containsLoan, Val.countLoanMut, Val.countLoanShr, Val.countBorrowMut, Val.countBorrowShrRes] using ih hw
  | pair u₀ u₁ ih₀ ih₁ =>
    simp only [Val.containsLoan, Bool.or_eq_false_iff] at hw
    obtain ⟨m₀, s₀, bm₀, bs₀⟩ := ih₀ hw.1
    obtain ⟨m₁, s₁, bm₁, bs₁⟩ := ih₁ hw.2
    exact ⟨by simp [Val.countLoanMut, m₀, m₁], by simp [Val.countLoanShr, s₀, s₁],
      by simp [Val.countBorrowMut, bm₀, bm₁], by simp [Val.countBorrowShrRes, bs₀, bs₁]⟩
  | loanMut ℓ' _ =>
    simp only [Val.containsLoan] at hw
    exact ⟨by simp [Val.countLoanMut, hw], rfl, rfl, rfl⟩
  | borrowShr ℓ' _ | borrowRes ℓ' _ =>
    simp only [Val.containsLoan] at hw
    exact ⟨rfl, rfl, rfl, by simp [Val.countBorrowShrRes, hw]⟩
  | borrowMut ℓ' u ih =>
    simp only [Val.containsLoan, Bool.or_eq_false_iff] at hw
    obtain ⟨m, s, bm, bs⟩ := ih hw.2
    exact ⟨m, s, by simp [Val.countBorrowMut, hw.1, bm], bs⟩
  | loanShr ℓ' u ih =>
    simp only [Val.containsLoan, Bool.or_eq_false_iff] at hw
    obtain ⟨m, s, bm, bs⟩ := ih hw.2
    exact ⟨m, by simp [Val.countLoanShr, hw.1, s], bm, bs⟩

/-! ## Section 2: `symShrLeaves` Bridge, `InitExtern` Inversions, & Stage 1a `InitParamBundle` / `InitParamsBundle` -/

theorem list_find?_unique_key {α β : Type} [BEq β] [LawfulBEq β]
    (key : α → β) {xs : List α} (hnd : (xs.map key).Nodup) {x : α} (hx : x ∈ xs) :
    xs.find? (fun y => key y == key x) = some x := by
  induction xs with
  | nil => cases hx
  | cons y ys ih =>
    simp only [List.map_cons, List.nodup_cons] at hnd
    simp only [List.find?_cons]
    rcases List.mem_cons.mp hx with rfl | htl
    · simp
    · have hne : key y ≠ key x := fun heq => hnd.1 (heq ▸ List.mem_map_of_mem htl)
      simp [beq_false_of_ne hne, ih hnd.2 htl]

theorem SymShrTokMatch.split_append {shr : ShrList}
    {l₀ l₁ : List (LLBC.Loan × Ty × DataVal)}
    (h : SymShrTokMatch shr (l₀ ++ l₁)) :
    ∃ s₀ s₁, shr = s₀ ++ s₁ ∧ SymShrTokMatch s₀ l₀ ∧ SymShrTokMatch s₁ l₁ :=
  symShrTokMatch_append_iff.mp h

theorem llbcLoansAt_eq_nil_of_isSymProjHead {r : RegionVar} {τ : Ty} (v : LLBC.Val)
    (h : τ.isSymProjHead = Bool.true) : llbcLoansAt r τ v = [] := by
  cases τ <;> cases v <;> simp [Ty.isSymProjHead, llbcLoansAt] at h ⊢

theorem absProjMutOutputs_append_ent_concreteProjMut {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {γt : LLBC.ThreadId} {r : RegionVar} {S_sym : SymCtx}
    {A₀ A₁ : List AbsProj} {ps₀ ps₁ : List (Ty × LLBC.Val)}
    (hlen₀ : (A₀.filterMap AbsProj.projBorrowsSlotData?).length = ps₀.length)
    (h0 : ∀ hvs, hvs.length = ps₀.length →
      absProjMutOutputs (GF := GF) γt S_sym A₀ hvs ⊢ concreteProjMut γt r ps₀ hvs)
    (h1 : ∀ hvs, hvs.length = ps₁.length →
      absProjMutOutputs (GF := GF) γt S_sym A₁ hvs ⊢ concreteProjMut γt r ps₁ hvs)
    (hvs : List DataVal) (hlen_all : hvs.length = (ps₀ ++ ps₁).length) :
    absProjMutOutputs (GF := GF) γt S_sym (A₀ ++ A₁) hvs ⊢
      concreteProjMut γt r (ps₀ ++ ps₁) hvs := by
  have heq : hvs = hvs.take ps₀.length ++ hvs.drop ps₀.length :=
    (List.take_append_drop ps₀.length hvs).symm
  have hlen_t : (hvs.take ps₀.length).length = (A₀.filterMap AbsProj.projBorrowsSlotData?).length := by
    rw [List.length_take, hlen₀, hlen_all, List.length_append]; omega
  rw [heq]
  iintro H
  icases (absProjMutOutputs_append (GF := GF) hlen_t).mp $$ H with ⟨H₀, H₁⟩
  iapply (concreteProjMut_append ps₀ ps₁ (hvs.take ps₀.length ++ hvs.drop ps₀.length)).mpr
  have htl_take : (hvs.take ps₀.length ++ hvs.drop ps₀.length).take ps₀.length = hvs.take ps₀.length :=
    List.take_left' (by rw [List.length_take, hlen_all, List.length_append]; omega)
  have htl_drop : (hvs.take ps₀.length ++ hvs.drop ps₀.length).drop ps₀.length = hvs.drop ps₀.length :=
    List.drop_left' (by rw [List.length_take, hlen_all, List.length_append]; omega)
  rw [htl_take, htl_drop]
  isplitl [H₀]
  · iapply h0 _ (by rw [List.length_take, hlen_all, List.length_append]; omega) $$ H₀
  · iapply h1 _ (by rw [List.length_drop, hlen_all, List.length_append]; omega) $$ H₁

theorem concreteProjMut_ent_absProjMutInputs_append {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {γt : LLBC.ThreadId} {r : RegionVar} {S_sym : SymCtx}
    {A₀ A₁ : List AbsProj} {ps₀ ps₁ : List (Ty × LLBC.Val)}
    (hlen₀ : (A₀.filterMap AbsProj.projLoansSlotData?).length = ps₀.length)
    (h0 : ∀ hvs, hvs.length = ps₀.length →
      concreteProjMut (GF := GF) γt r ps₀ hvs ⊢ absProjMutInputs γt S_sym A₀ hvs)
    (h1 : ∀ hvs, hvs.length = ps₁.length →
      concreteProjMut (GF := GF) γt r ps₁ hvs ⊢ absProjMutInputs γt S_sym A₁ hvs)
    (hvs : List DataVal) (hlen_all : hvs.length = (ps₀ ++ ps₁).length) :
    concreteProjMut (GF := GF) γt r (ps₀ ++ ps₁) hvs ⊢
      absProjMutInputs γt S_sym (A₀ ++ A₁) hvs := by
  have heq : hvs = hvs.take ps₀.length ++ hvs.drop ps₀.length :=
    (List.take_append_drop ps₀.length hvs).symm
  have hlen_t : (hvs.take ps₀.length).length = (A₀.filterMap AbsProj.projLoansSlotData?).length := by
    rw [List.length_take, hlen₀, hlen_all, List.length_append]; omega
  iintro H
  icases (concreteProjMut_append ps₀ ps₁ hvs).mp $$ H with ⟨H₀, H₁⟩
  have htl_take : (hvs.take ps₀.length ++ hvs.drop ps₀.length).take ps₀.length = hvs.take ps₀.length :=
    List.take_left' (by rw [List.length_take, hlen_all, List.length_append]; omega)
  have htl_drop : (hvs.take ps₀.length ++ hvs.drop ps₀.length).drop ps₀.length = hvs.drop ps₀.length :=
    List.drop_left' (by rw [List.length_take, hlen_all, List.length_append]; omega)
  rw [heq]
  iapply (absProjMutInputs_append (GF := GF) hlen_t).mpr
  isplitl [H₀]
  · rw [htl_take]
    iapply h0 _ (by rw [List.length_take, hlen_all, List.length_append]; omega) $$ H₀
  · rw [htl_drop]
    iapply h1 _ (by rw [List.length_drop, hlen_all, List.length_append]; omega) $$ H₁

private theorem hasRef_eq_false_of_hasTopRef_false_of_flatMut : ∀ {t : Ty},
    t.hasTopRef = Bool.false → t.flatMut = Bool.true → t.hasRef = Bool.false
  | .bool, _, _ | .int, _, _ | .unit, _, _ | .rawPtr _, _, _
  | .unsafeCell _, _, _ | .adt _, _, _ => rfl
  | .ref _ _, htop, _ => by simp [Ty.hasTopRef] at htop
  | .refMut _ _, _, hflat => by
    simp only [Ty.flatMut, Bool.not_eq_true'] at hflat
    simp [Ty.hasRef, Ty.hasRef_eq_false_of_hasBorrows_false hflat]
  | .pair τ₀ τ₁, htop, hflat => by
    simp only [Ty.hasTopRef, Bool.or_eq_false_iff] at htop
    simp only [Ty.flatMut, Bool.and_eq_true] at hflat
    simp [Ty.hasRef, hasRef_eq_false_of_hasTopRef_false_of_flatMut htop.1 hflat.1,
      hasRef_eq_false_of_hasTopRef_false_of_flatMut htop.2 hflat.2]
  | .sum τ₀ τ₁, htop, hflat => by
    simp only [Ty.hasTopRef, Bool.or_eq_false_iff] at htop
    simp only [Ty.flatMut, Bool.and_eq_true] at hflat
    simp [Ty.hasRef, hasRef_eq_false_of_hasTopRef_false_of_flatMut htop.1 hflat.1,
      hasRef_eq_false_of_hasTopRef_false_of_flatMut htop.2 hflat.2]

theorem Ty.hasRef_of_hasTopRef : ∀ {τ : Ty}, τ.hasTopRef = Bool.true → τ.hasRef = Bool.true
  | .ref _ _, _ => rfl
  | .pair _ _, h | .sum _ _, h => by
    simp only [Ty.hasTopRef, Bool.or_eq_true] at h
    simp only [Ty.hasRef, Bool.or_eq_true]
    exact h.imp Ty.hasRef_of_hasTopRef Ty.hasRef_of_hasTopRef
  | .bool, h | .int, h | .unit, h | .rawPtr _, h | .refMut _ _, h | .unsafeCell _, h | .adt _, h => by
    simp [Ty.hasTopRef] at h

theorem TyMatchesLLBC.hasNoLoanShr {τ : Ty} {v_llbc : LLBC.Val} {hv : DataVal}
    (h : TyMatchesLLBC τ v_llbc hv) : v_llbc.hasNoLoanShr = Bool.true := by
  induction h with
  | plain _ hp => exact hp.to_ownPlainVal.hasNoLoanShr
  | pair _ _ ih₀ ih₁ => simp [LLBC.Val.hasNoLoanShr, ih₀, ih₁]
  | «mut» _ hp => simp [LLBC.Val.hasNoLoanShr, hp.to_ownPlainVal.hasNoLoanShr]
  | shr _ | adt _ _ _ _ | shrProj _ _ _ => rfl
  | left _ _ ih | right _ _ ih => simp [LLBC.Val.hasNoLoanShr, ih]
  | mutProj _ _ hown => simp [LLBC.Val.hasNoLoanShr, hown.hasNoLoanShr]

theorem OwnPlainValTy.to_shrPlainValTy_of_canUnfoldShared {τ : Ty} {u : LLBC.Val} {hv : DataVal}
    (hunf : τ.canUnfoldShared = Bool.true) (h : OwnPlainValTy τ u hv) :
    ShrPlainValTy τ u hv := by
  induction h with
  | bool b => exact .bool b
  | int n => exact .int n
  | unit => exact .unit
  | pair _ _ ih₀ ih₁ =>
    simp only [Ty.canUnfoldShared, Bool.and_eq_true] at hunf
    exact .pair (ih₀ hunf.1) (ih₁ hunf.2)
  | _ => simp [Ty.canUnfoldShared] at hunf

theorem SymTyMatchesShr.to_tyMatchesLLBC_of_canUnfoldShared {τ : Ty} {u : LLBC.Val} {hv : DataVal}
    (hunf : τ.canUnfoldShared = Bool.true) (h : SymTyMatchesShr τ u hv) :
    TyMatchesLLBC τ u hv := by
  induction h with
  | bool b => exact .plain rfl (.bool b)
  | int n => exact .plain rfl (.int n)
  | unit => exact .plain rfl .unit
  | pair _ _ ih₀ ih₁ =>
    simp only [Ty.canUnfoldShared, Bool.and_eq_true] at hunf
    exact .pair (ih₀ hunf.1) (ih₁ hunf.2)
  | @ref _ τ' _ _ ht =>
    by_cases htb : τ'.hasBorrows = Bool.true
    · exact .shrProj htb (Ty.canUnfoldShared_flatMut hunf) ht
    · exact .shr (Bool.eq_false_iff.mpr htb)
  | _ => simp [Ty.canUnfoldShared] at hunf

theorem ProjOutput.ty_eqUpToRegions {Ω : State} {τ : Ty} {v : Val}
    {A : RegionVar → List Val × List AbsProj}
    (h : ProjOutput Ω τ v A) : EqUpToRegions v.ty τ := by
  induction h with
  | symbolic _ _ | symProj _ _ _ _ _ => exact EqUpToRegions.refl _
  | pair _ _ _ ih₀ ih₁ => exact EqUpToRegions.pair ih₀ ih₁
  | @shared ρ τ' _ _ _ _ _ _ _ =>
    rw [eqUpToRegions_iff_eraseRegions_eq]; rfl
  | @sharedUnfold ρ τ' _ _ _ _ _ _ _ _ =>
    rw [eqUpToRegions_iff_eraseRegions_eq]; rfl
  | @«mut» ρ τ' _ _ _ _ _ =>
    rw [eqUpToRegions_iff_eraseRegions_eq]; rfl

theorem Ty.canUnfoldShared_false_of_isSymProjHead {τ : Ty}
    (h : τ.isSymProjHead = Bool.true) : τ.canUnfoldShared = Bool.false := by
  cases τ <;> simp [Ty.isSymProjHead, Ty.canUnfoldShared] at h ⊢

theorem ProjOutput.projs_eq_nil_of_canUnfoldShared {Ω : State} {τ : Ty} {v : Val}
    {A : RegionVar → List Val × List AbsProj}
    (h : ProjOutput Ω τ v A) (hunf : τ.canUnfoldShared = Bool.true) (r : RegionVar) :
    (A r).2 = [] := by
  induction h with
  | symbolic _ _ | shared _ _ _ _ _ => rfl
  | sharedUnfold _ _ _ _ _ ih => exact ih hunf
  | pair _ _ _ ih₀ ih₁ =>
    simp only [Ty.canUnfoldShared, Bool.and_eq_true] at hunf
    dsimp only; rw [ih₀ hunf.1, ih₁ hunf.2]; rfl
  | «mut» _ _ _ => simp [Ty.canUnfoldShared] at hunf
  | symProj _ _ _ hhead _ =>
    rw [Ty.canUnfoldShared_false_of_isSymProjHead hhead] at hunf; cases hunf

theorem InitExtern.projs_eq_nil_of_canUnfoldShared {Ω : State} {τ : Ty}
    {A : RegionVar → List Val × List AbsProj}
    (h : InitExtern Ω τ A) (hunf : τ.canUnfoldShared = Bool.true) (r : RegionVar) :
    (A r).2 = [] := by
  induction h with
  | symbolic _ => rfl
  | shared _ _ | sharedOpaque _ _ _ _ _ => dsimp only; split <;> rfl
  | sharedUnfold _ _ _ _ _ ih => exact ih hunf
  | pair _ _ _ _ ih₀ ih₁ =>
    simp only [Ty.canUnfoldShared, Bool.and_eq_true] at hunf
    dsimp only; rw [ih₀ hunf.1, ih₁ hunf.2]; rfl
  | «mut» _ _ => simp [Ty.canUnfoldShared] at hunf
  | symProj _ _ _ hhead _ =>
    rw [Ty.canUnfoldShared_false_of_isSymProjHead hhead] at hunf; cases hunf

theorem llbcLoansAt_eq_nil_of_canUnfoldShared (r : RegionVar) :
    ∀ {τ : Ty} (u : LLBC.Val), τ.canUnfoldShared = Bool.true → llbcLoansAt r τ u = []
  | .bool, _, _ | .int, _, _ | .unit, _, _ | .ref _ _, _, _ => rfl
  | .pair τ₀ τ₁, u, hunf => by
    cases u with
    | pair u₀ u₁ =>
      simp only [Ty.canUnfoldShared, Bool.and_eq_true] at hunf
      simp [llbcLoansAt, llbcLoansAt_eq_nil_of_canUnfoldShared r u₀ hunf.1,
        llbcLoansAt_eq_nil_of_canUnfoldShared r u₁ hunf.2]
    | _ => simp [llbcLoansAt]
  | .rawPtr _, _, h | .refMut _ _, _, h | .sum _ _, _, h | .unsafeCell _, _, h | .adt _, _, h => by
    simp [Ty.canUnfoldShared] at h

theorem llbcMutProjSlotsAt_eq_nil_of_canUnfoldShared (r : RegionVar) :
    ∀ {τ : Ty} (u : LLBC.Val), τ.canUnfoldShared = Bool.true → llbcMutProjSlotsAt r τ u = []
  | .bool, _, _ | .int, _, _ | .unit, _, _ | .ref _ _, _, _ => rfl
  | .pair τ₀ τ₁, u, hunf => by
    cases u with
    | pair u₀ u₁ =>
      simp only [Ty.canUnfoldShared, Bool.and_eq_true] at hunf
      simp [llbcMutProjSlotsAt, llbcMutProjSlotsAt_eq_nil_of_canUnfoldShared r u₀ hunf.1,
        llbcMutProjSlotsAt_eq_nil_of_canUnfoldShared r u₁ hunf.2]
    | _ => simp [llbcMutProjSlotsAt]
  | .rawPtr _, _, h | .refMut _ _, _, h | .sum _ _, _, h | .unsafeCell _, _, h | .adt _, _, h => by
    simp [Ty.canUnfoldShared] at h

theorem adtShrSlotsAt_eq_nil_of_canUnfoldShared (r : RegionVar) :
    ∀ {τ : Ty} (u : LLBC.Val), τ.canUnfoldShared = Bool.true → adtShrSlotsAt r τ u = []
  | .bool, _, _ | .int, _, _ | .unit, _, _ | .ref _ _, _, _ => rfl
  | .pair τ₀ τ₁, u, hunf => by
    cases u with
    | pair u₀ u₁ =>
      simp only [Ty.canUnfoldShared, Bool.and_eq_true] at hunf
      simp [adtShrSlotsAt, adtShrSlotsAt_eq_nil_of_canUnfoldShared r u₀ hunf.1,
        adtShrSlotsAt_eq_nil_of_canUnfoldShared r u₁ hunf.2]
    | _ => simp [adtShrSlotsAt]
  | .rawPtr _, _, h | .refMut _ _, _, h | .sum _ _, _, h | .unsafeCell _, _, h | .adt _, _, h => by
    simp [Ty.canUnfoldShared] at h

theorem Val.containsLoanShr_of_findSharedLoan? {v w : Val} {ℓ : Loan}
    (h : v.findSharedLoan? ℓ = some w) : v.containsLoanShr ℓ = Bool.true := by
  induction v generalizing w with
  | loanShr ℓ' u ih =>
    simp only [Val.findSharedLoan?] at h
    simp only [Val.containsLoanShr, Bool.or_eq_true, beq_iff_eq]
    by_cases heq : ℓ' = ℓ
    · exact .inl heq.symm
    · simp only [beq_false_of_ne heq, Bool.false_eq_true, ↓reduceIte] at h
      exact .inr (ih h)
  | pair v₀ v₁ ih₀ ih₁ =>
    simp only [Val.findSharedLoan?] at h
    simp only [Val.containsLoanShr, Bool.or_eq_true]
    cases h₀ : v₀.findSharedLoan? ℓ with
    | some _ => exact .inl (ih₀ h₀)
    | none => simp only [h₀] at h; exact .inr (ih₁ h)
  | left _ _ ih | right _ _ ih | borrowMut _ _ ih =>
    exact ih h
  | _ => simp [Val.findSharedLoan?] at h

theorem symShrLeaves_to_shrTokMatch_refl {τ : Ty} {v_llbc : LLBC.Val} {hv : DataVal} {shr : ShrList}
    (hflat : τ.flatMut = Bool.true) (hm : SymTyMatchesOwn τ v_llbc hv)
    (hsm : SymShrTokMatch shr (symShrLeaves τ v_llbc hv)) :
    ∃ xs : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val),
      ShrTokMatch xs (llbcShrLeaves τ v_llbc hv) ∧
      (xs.map fun x => (x.2.1, x.2.2.1, x.2.2.2)) = shr := by
  suffices hgen : ∀ (n : Nat),
      (∀ (τ : Ty) (v_llbc : LLBC.Val) (hv : DataVal),
        SymTyMatchesOwn τ v_llbc hv → ∀ (shr : ShrList),
        shr.length ≤ n → τ.flatMut = Bool.true →
        SymShrTokMatch shr (symShrLeaves τ v_llbc hv) →
        ∃ xs : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val),
          ShrTokMatch xs (llbcShrLeaves τ v_llbc hv) ∧
          (xs.map fun x => (x.2.1, x.2.2.1, x.2.2.2)) = shr) ∧
      (∀ (τ : Ty) (v_llbc : LLBC.Val) (hv : DataVal),
        SymTyMatchesShr τ v_llbc hv → ∀ (shr : ShrList),
        shr.length ≤ n → τ.flatMut = Bool.true →
        SymShrTokMatch shr (symShrLeaves τ v_llbc hv) →
        ∃ xs : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val),
          ShrTokMatch xs (llbcShrLeaves τ v_llbc hv) ∧
          (xs.map fun x => (x.2.1, x.2.2.1, x.2.2.2)) = shr) from
    (hgen shr.length).1 τ v_llbc hv hm shr (Nat.le_refl _) hflat hsm
  intro n
  refine Nat.strongRecOn n (fun n ih_n => ?_)
  have hshr_part : ∀ (τ : Ty) (v_llbc : LLBC.Val) (hv : DataVal),
      SymTyMatchesShr τ v_llbc hv → ∀ (shr : ShrList),
      shr.length ≤ n → τ.flatMut = Bool.true →
      SymShrTokMatch shr (symShrLeaves τ v_llbc hv) →
      ∃ xs : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val),
        ShrTokMatch xs (llbcShrLeaves τ v_llbc hv) ∧
        (xs.map fun x => (x.2.1, x.2.2.1, x.2.2.2)) = shr := by
    intro τ v_llbc hv hm
    induction hm with
    | bool _ | int _ | unit | rawPtr _ _ _ | unsafeCell _ _ | adt _ _ _ =>
      intro shr _ _ hsm
      dsimp only [symShrLeaves, llbcShrLeaves] at hsm ⊢
      rw [SymShrTokMatch.nil_iff] at hsm; subst hsm
      exact ⟨[], ShrTokMatch.nil, rfl⟩
    | refMut _ _ _ _ _ _ _ =>
      intro shr _ hflat hsm
      simp only [Ty.flatMut, Bool.not_eq_true'] at hflat
      have hnr := Ty.hasRef_eq_false_of_hasBorrows_false hflat
      dsimp only [symShrLeaves, llbcShrLeaves] at hsm ⊢
      simp only [hnr, Bool.false_eq_true, ↓reduceIte, SymShrTokMatch.nil_iff] at hsm ⊢
      subst hsm; exact ⟨[], ShrTokMatch.nil, rfl⟩
    | @ref ρ τ₀ ℓ hv₀ _ =>
      intro shr hlen hflat hsm
      dsimp only [Ty.flatMut] at hflat
      dsimp only [symShrLeaves, llbcShrLeaves] at hsm ⊢
      cases shr with
      | nil => simp at hsm
      | cons x rest =>
        rcases x with ⟨ℓ_pl, q, u_pl⟩
        rw [SymShrTokMatch_cons_cons] at hsm
        rcases hsm with ⟨rfl, hshr_u, hsz_u, htail⟩
        have hmatch_pt :
            (if τ₀.hasBorrows then SymTyMatchesShr τ₀ u_pl hv₀ ∧ τ₀.flatMut = Bool.true
             else ShrPlainValTy τ₀ u_pl hv₀) := by
          split
          · exact ⟨hshr_u, hflat⟩
          · rename_i hnb; exact hshr_u.to_shrPlainValTy (Bool.eq_false_iff.mpr hnb)
        cases hhr : τ₀.hasRef
        · simp only [hhr, Bool.false_eq_true, ↓reduceIte, SymShrTokMatch.nil_iff] at htail
          subst htail
          refine ⟨[(ρ, ℓ_pl, q, u_pl)], ?_, rfl⟩
          rw [ShrTokMatch_cons_cons]
          exact ⟨rfl, rfl, hmatch_pt, hsz_u, by simp [hhr]⟩
        · simp only [hhr, ↓reduceIte] at htail
          cases hsp : splitShrFor τ₀ u_pl rest with
          | none => rw [hsp] at htail; cases htail
          | some p =>
            rcases p with ⟨shr_sub, shr_after⟩
            rw [hsp] at htail; dsimp only at htail
            rcases htail with ⟨hsub, hafter⟩
            rw [SymShrTokMatch.nil_iff] at hafter; subst hafter
            have happ := (splitShrListFor_eq_some_append _ hsp).1
            rw [List.append_nil] at happ; subst happ
            obtain ⟨xs_sub, hxs_sub, hmap_sub⟩ :=
              (ih_n shr_sub.length (by simp at hlen; omega)).2 τ₀ u_pl hv₀ hshr_u shr_sub
                (Nat.le_refl _) hflat hsub
            have hsp_xs : splitCallShrFor τ₀ u_pl xs_sub = some (xs_sub, []) :=
              ShrTokMatch_splitCallShrFor_eq_some_of_shr hshr_u hxs_sub
            refine ⟨(ρ, ℓ_pl, q, u_pl) :: xs_sub, ?_, by simp [hmap_sub]⟩
            rw [ShrTokMatch_cons_cons]
            refine ⟨rfl, rfl, hmatch_pt, hsz_u, ?_⟩
            simp only [hhr, ↓reduceIte, hsp_xs]
            exact ⟨hxs_sub, ShrTokMatch.nil⟩
    | @pair τ₀ τ₁ v₀ v₁ hv₀ hv₁ _ _ ih₀ ih₁ =>
      intro shr hlen hflat hsm
      simp only [Ty.flatMut, Bool.and_eq_true] at hflat
      dsimp only [symShrLeaves, llbcShrLeaves] at hsm ⊢
      obtain ⟨s₀, s₁, rfl, hs₀, hs₁⟩ := SymShrTokMatch.split_append hsm
      obtain ⟨xs₀, hxs₀, heq₀⟩ := ih₀ s₀ (by simp at hlen; omega) hflat.1 hs₀
      obtain ⟨xs₁, hxs₁, heq₁⟩ := ih₁ s₁ (by simp at hlen; omega) hflat.2 hs₁
      exact ⟨xs₀ ++ xs₁, .append hxs₀ hxs₁, by rw [List.map_append, heq₀, heq₁]⟩
    | left _ _ ih =>
      intro shr hlen hflat hsm
      simp only [Ty.flatMut, Bool.and_eq_true] at hflat
      exact ih shr hlen hflat.1 hsm
    | right _ _ ih =>
      intro shr hlen hflat hsm
      simp only [Ty.flatMut, Bool.and_eq_true] at hflat
      exact ih shr hlen hflat.2 hsm
  refine ⟨?_, hshr_part⟩
  intro τ v_llbc hv hm
  induction hm with
  | bool _ | int _ | unit | rawPtr _ _ _ | unsafeCell _ _ _ | adt _ _ _ _ =>
    intro shr _ _ hsm
    dsimp only [symShrLeaves, llbcShrLeaves] at hsm ⊢
    rw [SymShrTokMatch.nil_iff] at hsm; subst hsm
    exact ⟨[], ShrTokMatch.nil, rfl⟩
  | refMut _ _ _ _ _ _ _ =>
    intro shr _ hflat hsm
    simp only [Ty.flatMut, Bool.not_eq_true'] at hflat
    have hnr := Ty.hasRef_eq_false_of_hasBorrows_false hflat
    dsimp only [symShrLeaves, llbcShrLeaves] at hsm ⊢
    simp only [hnr, Bool.false_eq_true, ↓reduceIte, SymShrTokMatch.nil_iff] at hsm ⊢
    subst hsm; exact ⟨[], ShrTokMatch.nil, rfl⟩
  | @ref ρ τ₀ ℓ hv₀ _ =>
    intro shr hlen hflat hsm
    dsimp only [Ty.flatMut] at hflat
    dsimp only [symShrLeaves, llbcShrLeaves] at hsm ⊢
    cases shr with
    | nil => simp at hsm
    | cons x rest =>
      rcases x with ⟨ℓ_pl, q, u_pl⟩
      rw [SymShrTokMatch_cons_cons] at hsm
      rcases hsm with ⟨rfl, hshr_u, hsz_u, htail⟩
      have hmatch_pt :
          (if τ₀.hasBorrows then SymTyMatchesShr τ₀ u_pl hv₀ ∧ τ₀.flatMut = Bool.true
           else ShrPlainValTy τ₀ u_pl hv₀) := by
        split
        · exact ⟨hshr_u, hflat⟩
        · rename_i hnb; exact hshr_u.to_shrPlainValTy (Bool.eq_false_iff.mpr hnb)
      cases hhr : τ₀.hasRef
      · simp only [hhr, Bool.false_eq_true, ↓reduceIte, SymShrTokMatch.nil_iff] at htail
        subst htail
        refine ⟨[(ρ, ℓ_pl, q, u_pl)], ?_, rfl⟩
        rw [ShrTokMatch_cons_cons]
        exact ⟨rfl, rfl, hmatch_pt, hsz_u, by simp [hhr]⟩
      · simp only [hhr, ↓reduceIte] at htail
        cases hsp : splitShrFor τ₀ u_pl rest with
        | none => rw [hsp] at htail; cases htail
        | some p =>
          rcases p with ⟨shr_sub, shr_after⟩
          rw [hsp] at htail; dsimp only at htail
          rcases htail with ⟨hsub, hafter⟩
          rw [SymShrTokMatch.nil_iff] at hafter; subst hafter
          have happ := (splitShrListFor_eq_some_append _ hsp).1
          rw [List.append_nil] at happ; subst happ
          obtain ⟨xs_sub, hxs_sub, hmap_sub⟩ :=
            (ih_n shr_sub.length (by simp at hlen; omega)).2 τ₀ u_pl hv₀ hshr_u shr_sub
              (Nat.le_refl _) hflat hsub
          have hsp_xs : splitCallShrFor τ₀ u_pl xs_sub = some (xs_sub, []) :=
            ShrTokMatch_splitCallShrFor_eq_some_of_shr hshr_u hxs_sub
          refine ⟨(ρ, ℓ_pl, q, u_pl) :: xs_sub, ?_, by simp [hmap_sub]⟩
          rw [ShrTokMatch_cons_cons]
          refine ⟨rfl, rfl, hmatch_pt, hsz_u, ?_⟩
          simp only [hhr, ↓reduceIte, hsp_xs]
          exact ⟨hxs_sub, ShrTokMatch.nil⟩
  | @pair τ₀ τ₁ v₀ v₁ hv₀ hv₁ _ _ ih₀ ih₁ =>
    intro shr hlen hflat hsm
    simp only [Ty.flatMut, Bool.and_eq_true] at hflat
    dsimp only [symShrLeaves, llbcShrLeaves] at hsm ⊢
    obtain ⟨s₀, s₁, rfl, hs₀, hs₁⟩ := SymShrTokMatch.split_append hsm
    obtain ⟨xs₀, hxs₀, heq₀⟩ := ih₀ s₀ (by simp at hlen; omega) hflat.1 hs₀
    obtain ⟨xs₁, hxs₁, heq₁⟩ := ih₁ s₁ (by simp at hlen; omega) hflat.2 hs₁
    exact ⟨xs₀ ++ xs₁, .append hxs₀ hxs₁, by rw [List.map_append, heq₀, heq₁]⟩
  | left _ _ ih =>
    intro shr hlen hflat hsm
    simp only [Ty.flatMut, Bool.and_eq_true] at hflat
    exact ih shr hlen hflat.1 hsm
  | right _ _ ih =>
    intro shr hlen hflat hsm
    simp only [Ty.flatMut, Bool.and_eq_true] at hflat
    exact ih shr hlen hflat.2 hsm

theorem InitExtern.inv_empty_of_hasBorrows_false {Ω : State} {τ : Ty}
    {A_ext : RegionVar → List Val × List AbsProj}
    (hnb : τ.hasBorrows = Bool.false) (h : InitExtern Ω τ A_ext) :
    ∀ r, A_ext r = ([], []) := by
  induction h with
  | symbolic _ => intro _; rfl
  | pair _ _ _ _ ih₀ ih₁ =>
    simp only [Ty.hasBorrows, Bool.or_eq_false_iff] at hnb
    intro r; simp [ih₀ hnb.1 r, ih₁ hnb.2 r]
  | shared _ _ | sharedOpaque _ _ _ _ _ | sharedUnfold _ _ _ _ _ | «mut» _ _ =>
    simp [Ty.hasBorrows] at hnb
  | symProj hbor _ _ _ _ => rw [hbor] at hnb; cases hnb

theorem InitExtern.inv_pair {Ω : State} {τ₀ τ₁ : Ty}
    {A_ext : RegionVar → List Val × List AbsProj}
    (h : InitExtern Ω (.pair τ₀ τ₁) A_ext) :
    ∃ A₀ A₁, (∀ r, A_ext r = ((A₀ r).1 ++ (A₁ r).1, (A₀ r).2 ++ (A₁ r).2)) ∧
      InitExtern Ω τ₀ A₀ ∧ InitExtern Ω τ₁ A₁ ∧ DisjAbsLoan A₀ A₁ ∧ DisjAbsSym A₀ A₁ := by
  cases h with
  | pair h₀ h₁ hdisj hdisjSym => exact ⟨_, _, fun _ => rfl, h₀, h₁, hdisj, hdisjSym⟩
  | symProj _ _ _ hhead _ => simp [Ty.isSymProjHead] at hhead
  | symbolic hnb =>
    simp only [Ty.hasBorrows, Bool.or_eq_false_iff] at hnb
    refine ⟨fun _ => ([], []), fun _ => ([], []), fun _ => rfl, .symbolic hnb.1, .symbolic hnb.2, ?_, ?_⟩
    · intro _ hℓ; obtain ⟨_, hmem⟩ := hℓ
      rcases hmem with ⟨_, hw, _⟩ | ⟨_, hp, _⟩
      · cases hw
      · cases hp
    · intro _ hσ; obtain ⟨_, hmem⟩ := hσ
      rcases hmem with ⟨_, hw, _⟩ | ⟨_, hp, _⟩
      · cases hw
      · cases hp

theorem InitExtern.inv_shared {Ω : State} {ρ : RegionVar} {τ : Ty}
    (htop : τ.hasTopRef = Bool.false)
    {A_ext : RegionVar → List Val × List AbsProj}
    (h : InitExtern Ω (.ref ρ τ) A_ext) :
    ∃ ℓ_ext, Ω.FreshLoan ℓ_ext ∧
      (∀ r, A_ext r = if r == ρ then ([.borrowShr ℓ_ext τ], []) else ([], [])) := by
  cases h with
  | symbolic hnb => simp [Ty.hasBorrows] at hnb
  | symProj _ _ _ hhead _ => simp [Ty.isSymProjHead] at hhead
  | @shared _ _ ℓ_ext _ hfl => exact ⟨ℓ_ext, hfl, fun _ => rfl⟩
  | @sharedOpaque _ _ ℓ_ext _ _ hfl _ _ => exact ⟨ℓ_ext, hfl, fun _ => rfl⟩
  | @sharedUnfold _ _ _ _ hbor hunf _ _ _ =>
    rw [Ty.canUnfoldShared_false_of_hasBorrows_of_hasTopRef_false hbor htop] at hunf
    cases hunf

theorem InitExtern.inv_sharedUnfold {Ω : State} {ρ : RegionVar} {τ : Ty}
    {A_ext : RegionVar → List Val × List AbsProj}
    (hbor : τ.hasBorrows = Bool.true) (hunf : τ.canUnfoldShared = Bool.true)
    (h : InitExtern Ω (.ref ρ τ) A_ext) :
    ∃ ℓ_ext A_ext_in, InitExtern Ω τ A_ext_in ∧ Ω.FreshLoan ℓ_ext ∧
      ¬ AbsMap.containsLoan A_ext_in ℓ_ext ∧
      (∀ r, A_ext r = ((if r == ρ then [.borrowShr ℓ_ext τ] else []) ++ (A_ext_in r).1, (A_ext_in r).2)) := by
  cases h with
  | symbolic hnb => simp [Ty.hasBorrows] at hnb
  | symProj _ _ _ hhead _ => simp [Ty.isSymProjHead] at hhead
  | shared hnb _ => rw [hnb] at hbor; cases hbor
  | sharedOpaque _ _ _ _ htop =>
    rw [Ty.canUnfoldShared_false_of_hasBorrows_of_hasTopRef_false hbor htop] at hunf
    cases hunf
  | @sharedUnfold _ _ ℓ_ext A_ext_in _ _ hfl hin hdisj =>
    exact ⟨ℓ_ext, A_ext_in, hin, hfl, hdisj, fun _ => rfl⟩

theorem InitExtern.inv_mut {Ω : State} {ρ : RegionVar} {τ : Ty}
    {A_ext : RegionVar → List Val × List AbsProj}
    (h : InitExtern Ω (.refMut ρ τ) A_ext) :
    ∃ ℓ_ext, Ω.FreshLoan ℓ_ext ∧ τ.hasBorrows = Bool.false ∧
      ∀ r, A_ext r = if r == ρ then ([.borrowMut ℓ_ext (.ignored τ)], []) else ([], []) := by
  cases h with
  | symbolic hnb => simp [Ty.hasBorrows] at hnb
  | symProj _ _ _ hhead _ => simp [Ty.isSymProjHead] at hhead
  | @«mut» _ _ ℓ_ext hnb hfl => exact ⟨ℓ_ext, hfl, hnb, fun _ => rfl⟩

theorem InitExtern.inv_symProj {Ω : State} {τ : Ty}
    {A_ext : RegionVar → List Val × List AbsProj}
    (hbor : τ.hasBorrows = Bool.true) (hhead : τ.isSymProjHead = Bool.true)
    (h : InitExtern Ω τ A_ext) :
    ∃ σ_ext, Ω.FreshSym σ_ext ∧ τ.flatMut = Bool.true ∧ τ.noRefInRef = Bool.true ∧
      A_ext = (fun r => if τ.containsRegion r then ([], [.projBorrows σ_ext τ [r]]) else ([], [])) := by
  cases h with
  | symbolic hnb => rw [hnb] at hbor; cases hbor
  | pair _ _ _ _ | shared _ _ | sharedOpaque _ _ _ _ _ | sharedUnfold _ _ _ _ _ | «mut» _ _ =>
    simp [Ty.isSymProjHead] at hhead
  | symProj _ hflat hfresh _ hnoRef => exact ⟨_, hfresh, hflat, hnoRef, rfl⟩

/-- Paired mutable-borrow leaf from `InitExtern` + `ProjOutput` + `TyMatchesLLBC`. -/
structure InitMutLeaf where
  ρ : RegionVar
  ℓ_out : Loan
  ℓ_ext : Loan
  ℓ_pl : LLBC.Loan
  τ : Ty

/-- Paired shared-borrow leaf from `InitExtern` + `ProjOutput` + `TyMatchesLLBC` + `ShrTokMatch`. -/
structure InitShrLeaf where
  ρ : RegionVar
  ℓ_out : Loan
  ℓ_ext : Loan
  ℓ_pl : LLBC.Loan
  q : PosFrac
  u_pl : LLBC.Val
  hv : DataVal
  σ : SymId
  τ : Ty
  v_in : Val := Val.mkSym σ τ
  isInParam : Bool := Bool.true
  isUnfolded : Bool := Bool.false

/-- Paired symbolic leaf from `ProjOutput` + `TyMatchesLLBC` / `ShrTokMatch`. -/
structure InitSymLeaf where
  σ : SymId
  τ : Ty
  hv : DataVal

/-- Paired `.symB` leaf at `InitSym` from `ProjOutput.symProj` / `InitExtern.symProj`
    or `ProjOutput.shared` / `InitExtern.sharedOpaque`. -/
structure InitSymBLeaf where
  σ : SymId
  σ_ext : SymId
  τ : Ty
  hv : DataVal
  real : SymReal
  shrArgs : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val)
  isOwned : Bool
  noRefInRef : τ.noRefInRef = Bool.true
  flatMut : τ.flatMut = Bool.true
  hasBorrows : τ.hasBorrows = Bool.true
  real_wf : match real with
    | .owned lv shrOrig =>
      SymTyMatchesOwn τ lv hv ∧ SymShrTokMatch shrOrig (symShrLeaves τ lv hv) ∧
        ShrTokMatch shrArgs (llbcShrLeaves τ lv hv) ∧
        shrOrig = shrArgs.map (fun x => (x.2.1, x.2.2.1, x.2.2.2)) ∧
        isOwned = Bool.true
    | .shared u_pl shrOrig =>
      τ.hasTopRef = Bool.false ∧ shrOrig = [] ∧ shrArgs = [] ∧
        SymTyMatchesShr τ u_pl hv ∧ u_pl.sizeof = τ.sizeof ∧
        isOwned = Bool.false

def shrOutHalfFold (shrs : List InitShrLeaf) : FracMap :=
  shrs.foldr (fun e acc => FracMap.add (FracMap.single e.ℓ_out e.q.half.toShrFrac) acc) FracMap.empty

theorem shrOutHalfFold_append (xs ys : List InitShrLeaf) :
    shrOutHalfFold (xs ++ ys) = FracMap.add (shrOutHalfFold xs) (shrOutHalfFold ys) := by
  induction xs with
  | nil => simp [shrOutHalfFold, FracMap.empty_add]
  | cons x xs ih =>
    change FracMap.add _ (shrOutHalfFold (xs ++ ys)) = FracMap.add (FracMap.add _ (shrOutHalfFold xs)) _
    rw [ih, FracMap.add_assoc]

/-- Parameter-side fraction map for `shrs`: `e.q.half` when `e.isInParam = true`, `none` otherwise. -/
def shrParamFracFold (shrs : List InitShrLeaf) : FracMap :=
  shrs.foldr (fun e acc =>
    if e.isInParam then FracMap.add (FracMap.single e.ℓ_out e.q.half.toShrFrac) acc else acc)
    FracMap.empty

/-- Pool-side fraction map for `shrs`: `e.q.half` when `e.isInParam = true`, full `e.q` otherwise. -/
def shrPoolFracFold (shrs : List InitShrLeaf) : FracMap :=
  shrs.foldr (fun e acc =>
    FracMap.add (FracMap.single e.ℓ_out (if e.isInParam then e.q.half else e.q).toShrFrac) acc)
    FracMap.empty

theorem shrParamFracFold_append (xs ys : List InitShrLeaf) :
    shrParamFracFold (xs ++ ys) = FracMap.add (shrParamFracFold xs) (shrParamFracFold ys) := by
  induction xs with
  | nil => simp [shrParamFracFold, FracMap.empty_add]
  | cons x xs ih =>
    change (if x.isInParam then FracMap.add (FracMap.single x.ℓ_out x.q.half.toShrFrac)
        (shrParamFracFold (xs ++ ys)) else shrParamFracFold (xs ++ ys)) =
      FracMap.add (if x.isInParam then FracMap.add (FracMap.single x.ℓ_out x.q.half.toShrFrac)
        (shrParamFracFold xs) else shrParamFracFold xs) (shrParamFracFold ys)
    cases h : x.isInParam <;> simp [ih, FracMap.add_assoc]

theorem shrPoolFracFold_append (xs ys : List InitShrLeaf) :
    shrPoolFracFold (xs ++ ys) = FracMap.add (shrPoolFracFold xs) (shrPoolFracFold ys) := by
  induction xs with
  | nil => simp [shrPoolFracFold, FracMap.empty_add]
  | cons x xs ih =>
    change FracMap.add _ (shrPoolFracFold (xs ++ ys)) = FracMap.add (FracMap.add _ (shrPoolFracFold xs)) _
    rw [ih, FracMap.add_assoc]

@[simp]
theorem shrParamFracFold_map_notInParam (shrs : List InitShrLeaf) :
    shrParamFracFold (shrs.map fun e => { e with isInParam := Bool.false }) = FracMap.empty := by
  induction shrs with
  | nil => rfl
  | cons x xs ih => simp [shrParamFracFold] at ih ⊢; exact ih

theorem shrParamFracFold_eq_shrOutHalfFold {shrs : List InitShrLeaf}
    (h : ∀ e ∈ shrs, e.isInParam = Bool.true) :
    shrParamFracFold shrs = shrOutHalfFold shrs := by
  induction shrs with
  | nil => rfl
  | cons x xs ih =>
    simp only [shrParamFracFold, shrOutHalfFold, List.foldr_cons, h x (.head _), ↓reduceIte]
    exact congrArg (FracMap.add _) (ih fun e he => h e (.tail _ he))

theorem shrPoolFracFold_eq_shrOutHalfFold {shrs : List InitShrLeaf}
    (h : ∀ e ∈ shrs, e.isInParam = Bool.true) :
    shrPoolFracFold shrs = shrOutHalfFold shrs := by
  induction shrs with
  | nil => rfl
  | cons x xs ih =>
    simp only [shrPoolFracFold, shrOutHalfFold, List.foldr_cons, h x (.head _), ↓reduceIte]
    exact congrArg (FracMap.add _) (ih fun e he => h e (.tail _ he))

theorem shrParamFracFold_apply {es : List InitShrLeaf}
    (hnd : (es.map InitShrLeaf.ℓ_out).Nodup) (ℓ : Loan) :
    shrParamFracFold es ℓ =
      ((es.find? (fun e => e.ℓ_out == ℓ)).bind fun e =>
        if e.isInParam then some e.q.half.toShrFrac else none) := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    obtain ⟨hnot, hnd_es⟩ := List.nodup_cons.mp hnd
    have hcons : shrParamFracFold (e :: es) =
        if e.isInParam then FracMap.add (FracMap.single e.ℓ_out e.q.half.toShrFrac) (shrParamFracFold es)
        else shrParamFracFold es := rfl
    rw [hcons, List.find?_cons]
    by_cases hp : e.isInParam = Bool.true
    · simp only [hp, ↓reduceIte, FracMap.add_apply, FracMap.single_apply]
      by_cases h : e.ℓ_out == ℓ
      · have heq := beq_iff_eq.mp h; subst heq
        have hnone : es.find? (fun e' => e'.ℓ_out == e.ℓ_out) = none :=
          List.find?_eq_none.mpr fun e' he' hc => hnot ((beq_iff_eq.mp hc) ▸ List.mem_map_of_mem he')
        rw [h]; simp [ih hnd_es, hnone, optQpAdd, hp]
      · have hne : ℓ ≠ e.ℓ_out := fun he => h (he ▸ beq_self_eq_true _)
        simp [hne, h, ih hnd_es, optQpAdd]
    · have hpf : e.isInParam = Bool.false := Bool.eq_false_iff.mpr hp
      simp only [hpf, Bool.false_eq_true, ↓reduceIte]
      by_cases h : e.ℓ_out == ℓ
      · have heq := beq_iff_eq.mp h; subst heq
        have hnone : es.find? (fun e' => e'.ℓ_out == e.ℓ_out) = none :=
          List.find?_eq_none.mpr fun e' he' hc => hnot ((beq_iff_eq.mp hc) ▸ List.mem_map_of_mem he')
        rw [h, ih hnd_es, hnone]; simp [hpf]
      · simp [h, ih hnd_es]

theorem shrPoolFracFold_apply {es : List InitShrLeaf}
    (hnd : (es.map InitShrLeaf.ℓ_out).Nodup) (ℓ : Loan) :
    shrPoolFracFold es ℓ =
      ((es.find? (fun e => e.ℓ_out == ℓ)).map fun e =>
        (if e.isInParam then e.q.half else e.q).toShrFrac) := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    obtain ⟨hnot, hnd_es⟩ := List.nodup_cons.mp hnd
    have hcons : shrPoolFracFold (e :: es) ℓ =
        optQpAdd (FracMap.single e.ℓ_out (if e.isInParam then e.q.half else e.q).toShrFrac ℓ)
          (shrPoolFracFold es ℓ) := rfl
    rw [hcons, List.find?_cons, FracMap.single_apply]
    by_cases h : e.ℓ_out == ℓ
    · have heq := beq_iff_eq.mp h; subst heq
      have hnone : es.find? (fun e' => e'.ℓ_out == e.ℓ_out) = none :=
        List.find?_eq_none.mpr fun e' he' hc => hnot ((beq_iff_eq.mp hc) ▸ List.mem_map_of_mem he')
      rw [ih hnd_es, hnone]; simp [optQpAdd]
    · have hne : ℓ ≠ e.ℓ_out := fun he => h (he ▸ beq_self_eq_true _)
      rw [ih hnd_es]; simp [hne, h, optQpAdd]

theorem shrParamFracFold_add_shrPoolFracFold (shrs : List InitShrLeaf) :
    FracMap.add (shrParamFracFold shrs) (shrPoolFracFold shrs) =
      shrs.foldr (fun e acc => FracMap.add (FracMap.single e.ℓ_out e.q.toShrFrac) acc) FracMap.empty := by
  induction shrs with
  | nil => exact FracMap.empty_add _
  | cons e es ih =>
    have hcons_p : shrParamFracFold (e :: es) =
        if e.isInParam then FracMap.add (FracMap.single e.ℓ_out e.q.half.toShrFrac) (shrParamFracFold es)
        else shrParamFracFold es := rfl
    have hcons_q : shrPoolFracFold (e :: es) =
        FracMap.add (FracMap.single e.ℓ_out (if e.isInParam then e.q.half else e.q).toShrFrac)
          (shrPoolFracFold es) := rfl
    rw [hcons_p, hcons_q]
    have hstep : FracMap.add
        (if e.isInParam then FracMap.add (FracMap.single e.ℓ_out e.q.half.toShrFrac) (shrParamFracFold es)
         else shrParamFracFold es)
        (FracMap.add (FracMap.single e.ℓ_out (if e.isInParam then e.q.half else e.q).toShrFrac)
          (shrPoolFracFold es)) =
        FracMap.add (FracMap.single e.ℓ_out e.q.toShrFrac)
          (FracMap.add (shrParamFracFold es) (shrPoolFracFold es)) := by
      cases hp : e.isInParam
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rw [FracMap.add_comm (shrParamFracFold es), FracMap.add_assoc,
          FracMap.add_comm (shrPoolFracFold es) (shrParamFracFold es)]
      · simp only [↓reduceIte]
        have hsum : FracMap.add (FracMap.single e.ℓ_out e.q.half.toShrFrac)
            (FracMap.single e.ℓ_out e.q.half.toShrFrac) =
            FracMap.single e.ℓ_out e.q.toShrFrac := by
          funext ℓ; rw [FracMap.add_apply]
          by_cases h : ℓ = e.ℓ_out
          · subst h; simp only [FracMap.single_apply, beq_self_eq_true, ↓reduceIte, optQpAdd]
            congr 1; exact PosFrac.half_toShrFrac e.q ▸ ShrFrac.half_add_half e.q.toShrFrac
          · simp [FracMap.single_apply, h, optQpAdd]
        rw [← hsum, FracMap.add_assoc, FracMap.add_comm (shrParamFracFold es),
          FracMap.add_assoc, ← FracMap.add_assoc (FracMap.single e.ℓ_out e.q.half.toShrFrac),
          FracMap.add_comm (shrPoolFracFold es)]
    rw [hstep, ih]; rfl

theorem list_optShrTok_iff_shrTokBag {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    {γt : LLBC.ThreadId} {L : Loan → LLBC.Loan} {S : ShrCtx}
    {es : List InitShrLeaf} (f_leaf : InitShrLeaf → ShrFrac)
    (hnd : (es.map InitShrLeaf.ℓ_out).Nodup) :
    ([∗list] e ∈ es, optShrTok (GF := GF) γt L S e.ℓ_out (some (f_leaf e))) ⊣⊢
      shrTokBag γt L S
        (es.foldr (fun e acc => FracMap.add (FracMap.single e.ℓ_out (f_leaf e)) acc) FracMap.empty)
        (es.map InitShrLeaf.ℓ_out) := by
  have hfind_mem : ∀ {xs : List InitShrLeaf} {ℓ : Loan} {x : InitShrLeaf},
      xs.find? (fun e => e.ℓ_out == ℓ) = some x → x ∈ xs ∧ x.ℓ_out = ℓ := by
    intro xs ℓ x hf; induction xs with
    | nil => simp at hf
    | cons y ys ih =>
      simp only [List.find?_cons] at hf
      cases hy : y.ℓ_out == ℓ <;> simp only [hy] at hf
      · obtain ⟨hm, heq⟩ := ih hf; exact ⟨.tail _ hm, heq⟩
      · cases hf; exact ⟨.head _, beq_iff_eq.mp hy⟩
  have hfold_apply : ∀ (xs : List InitShrLeaf), (xs.map InitShrLeaf.ℓ_out).Nodup → ∀ ℓ,
      (xs.foldr (fun e acc => FracMap.add (FracMap.single e.ℓ_out (f_leaf e)) acc) FracMap.empty) ℓ =
        ((xs.find? (fun e => e.ℓ_out == ℓ)).map f_leaf) := by
    intro xs hnd_x ℓ; induction xs with
    | nil => rfl
    | cons e es ih =>
      obtain ⟨hnot, hnd_es⟩ := List.nodup_cons.mp hnd_x
      simp only [List.foldr_cons, FracMap.add_apply, FracMap.single_apply, List.find?_cons]
      by_cases h : e.ℓ_out == ℓ
      · have heq := beq_iff_eq.mp h; subst heq
        have hnone : es.find? (fun e' => e'.ℓ_out == e.ℓ_out) = none :=
          List.find?_eq_none.mpr fun e' he' hc => hnot ((beq_iff_eq.mp hc) ▸ List.mem_map_of_mem he')
        rw [ih hnd_es, hnone]; simp [optQpAdd]
      · have hne : ℓ ≠ e.ℓ_out := fun he => h (he ▸ beq_self_eq_true _)
        rw [ih hnd_es]; simp [hne, h, optQpAdd]
  induction es with
  | nil =>
    simp only [List.foldr_nil, List.map_nil]
    dsimp only [BI.bigSepL, shrTokBag]
    exact .rfl
  | cons e es ih =>
    obtain ⟨hnot, hnd_es⟩ := List.nodup_cons.mp hnd
    have hih := ih hnd_es
    dsimp only [BI.bigSepL, List.foldr_cons, List.map_cons]
    have hadd := shrTokBag_add (GF := GF) γt L S (FracMap.single e.ℓ_out (f_leaf e))
      (es.foldr (fun e acc => FracMap.add (FracMap.single e.ℓ_out (f_leaf e)) acc) FracMap.empty)
      (e.ℓ_out :: es.map InitShrLeaf.ℓ_out)
    have hsng := shrTokBag_single (GF := GF) (γt := γt) (L := L) (S := S)
      (ℓ := e.ℓ_out) (q := f_leaf e) (ls := e.ℓ_out :: es.map InitShrLeaf.ℓ_out)
      List.mem_cons_self hnd
    have hrel := shrTokBag_relist (GF := GF) (γt := γt) (L := L) (S := S)
      (f := es.foldr (fun e acc => FracMap.add (FracMap.single e.ℓ_out (f_leaf e)) acc) FracMap.empty)
      hnd_es hnd
      (fun ℓ hs => by
        rw [hfold_apply es hnd_es ℓ] at hs
        cases hf : es.find? (fun e' => e'.ℓ_out == ℓ) with
        | none => simp [hf] at hs
        | some e' =>
          obtain ⟨hm, heq⟩ := hfind_mem hf
          exact heq ▸ List.mem_map_of_mem (f := InitShrLeaf.ℓ_out) hm)
      (fun ℓ hs => by
        rw [hfold_apply es hnd_es ℓ] at hs
        cases hf : es.find? (fun e' => e'.ℓ_out == ℓ) with
        | none => simp [hf] at hs
        | some e' =>
          obtain ⟨hm, heq⟩ := hfind_mem hf
          exact List.mem_cons_of_mem _ (heq ▸ List.mem_map_of_mem (f := InitShrLeaf.ℓ_out) hm))
    have hrel_eqv : shrTokBag (GF := GF) γt L S
        (es.foldr (fun e acc => FracMap.add (FracMap.single e.ℓ_out (f_leaf e)) acc) FracMap.empty)
        (es.map InitShrLeaf.ℓ_out) ⊣⊢
        shrTokBag γt L S
        (es.foldr (fun e acc => FracMap.add (FracMap.single e.ℓ_out (f_leaf e)) acc) FracMap.empty)
        (e.ℓ_out :: es.map InitShrLeaf.ℓ_out) := ⟨hrel.1, hrel.2⟩
    exact ⟨(BI.sep_mono hsng.symm.1 (hih.trans hrel_eqv).1).trans hadd.symm.1,
      hadd.symm.2.trans (BI.sep_mono hsng.symm.2 (hih.trans hrel_eqv).2)⟩

/-- External symbolic-projector context pinning `σ_ext ↦ real` from `InitSym`. -/
def initExtSymCtx (symBs : List InitSymBLeaf) (σ : SymId) : Option SymReal :=
  ((symBs.filter InitSymBLeaf.isOwned).find? (fun b => b.σ_ext == σ)).map InitSymBLeaf.real

/-- Initial symbolic-projector context mapping both `b.σ ↦ b.real` and `b.σ_ext ↦ b.real`. -/
def initSymCtx (symBs : List InitSymBLeaf) (σ : SymId) : Option SymReal :=
  match symBs.find? (fun b => b.σ == σ) with
  | some b => some b.real
  | none => initExtSymCtx symBs σ

theorem initExtSymCtx_apply_of_mem {symBs : List InitSymBLeaf}
    (hnd : ((symBs.filter InitSymBLeaf.isOwned).map InitSymBLeaf.σ_ext).Nodup)
    {b : InitSymBLeaf} (hb : b ∈ symBs) (hown : b.isOwned = Bool.true) :
    initExtSymCtx symBs b.σ_ext = some b.real := by
  have hm : b ∈ symBs.filter InitSymBLeaf.isOwned := List.mem_filter.mpr ⟨hb, hown⟩
  have hf : (symBs.filter InitSymBLeaf.isOwned).find? (fun x => x.σ_ext == b.σ_ext) = some b :=
    list_find?_unique_key InitSymBLeaf.σ_ext hnd hm
  simp [initExtSymCtx, hf]

theorem initSymCtx_apply_param {symBs : List InitSymBLeaf}
    (hnd : (symBs.map InitSymBLeaf.σ).Nodup)
    {b : InitSymBLeaf} (hb : b ∈ symBs) :
    initSymCtx symBs b.σ = some b.real := by
  have hf : symBs.find? (fun x => x.σ == b.σ) = some b :=
    list_find?_unique_key InitSymBLeaf.σ hnd hb
  simp [initSymCtx, hf]

theorem initSymCtx_apply_ext {symBs : List InitSymBLeaf}
    (hnd_ext : ((symBs.filter InitSymBLeaf.isOwned).map InitSymBLeaf.σ_ext).Nodup)
    (hdisj : ∀ b ∈ symBs, b.isOwned = Bool.true → ∀ b' ∈ symBs, b.σ_ext ≠ b'.σ)
    {b : InitSymBLeaf} (hb : b ∈ symBs) (hown : b.isOwned = Bool.true) :
    initSymCtx symBs b.σ_ext = some b.real := by
  have hnone : symBs.find? (fun x => x.σ == b.σ_ext) = none :=
    List.find?_eq_none.mpr fun x hx hc => hdisj b hb hown x hx (beq_iff_eq.mp hc).symm
  simp only [initSymCtx, hnone]
  exact initExtSymCtx_apply_of_mem hnd_ext hb hown

/-- Recursive structural correspondence for the unfolded inner value `v_in` inside `.loanShr ℓ_out v_in`
    produced by `ProjOutput.sharedUnfold` (containing only `.sym`, `.pair`, `.borrowShr`). -/
inductive UnfoldedValMatch (syms : List InitSymLeaf) (shrs : List InitShrLeaf) :
    Ty → Val → LLBC.Val → DataVal → Prop where
  | sym {τ : Ty} {σ : SymId} {u_pl : LLBC.Val} {hv : DataVal} :
      τ.hasBorrows = Bool.false →
      τ.canUnfoldShared = Bool.true →
      (σ, τ, hv) ∈ syms.map (fun s => (s.σ, s.τ, s.hv)) →
      OwnPlainValTy τ u_pl hv → u_pl.sizeof = τ.sizeof →
      UnfoldedValMatch syms shrs τ (.sym σ τ) u_pl hv
  | pair {τ₀ τ₁ : Ty} {v₀ v₁ : Val} {u₀ u₁ : LLBC.Val} {hv₀ hv₁ : DataVal} :
      UnfoldedValMatch syms shrs τ₀ v₀ u₀ hv₀ →
      UnfoldedValMatch syms shrs τ₁ v₁ u₁ hv₁ →
      UnfoldedValMatch syms shrs (.pair τ₀ τ₁) (.pair v₀ v₁) (.pair u₀ u₁) (.pair hv₀ hv₁)
  | borrowShr {ρ₀ : RegionVar} {τ_in : Ty} {ℓ_out : Loan} {ℓ_pl : LLBC.Loan} {hv : DataVal} :
      (ℓ_out, ℓ_pl, hv, τ_in) ∈ shrs.map (fun e => (e.ℓ_out, e.ℓ_pl, e.hv, e.τ)) →
      UnfoldedValMatch syms shrs (.ref ρ₀ τ_in) (.borrowShr ℓ_out τ_in) (.borrowShr ℓ_pl) hv

theorem UnfoldedValMatch.mono {syms syms' : List InitSymLeaf} {shrs shrs' : List InitShrLeaf}
    (hsy : ∀ s ∈ syms, s ∈ syms')
    (hsh : ∀ x ∈ shrs.map (fun e => (e.ℓ_out, e.ℓ_pl, e.hv, e.τ)),
      x ∈ shrs'.map (fun e => (e.ℓ_out, e.ℓ_pl, e.hv, e.τ))) :
    ∀ {τ : Ty} {v : Val} {u_pl : LLBC.Val} {hv : DataVal},
      UnfoldedValMatch syms shrs τ v u_pl hv → UnfoldedValMatch syms' shrs' τ v u_pl hv := by
  intro τ v u_pl hv h
  induction h with
  | sym hnb hunf hm hp hsz =>
    refine .sym hnb hunf ?_ hp hsz
    obtain ⟨s, hs, hseq⟩ := List.mem_map.mp hm
    rw [← hseq]; exact List.mem_map_of_mem (hsy s hs)
  | pair _ _ ih₀ ih₁ => exact .pair ih₀ ih₁
  | borrowShr hm => exact .borrowShr (hsh _ hm)

theorem UnfoldedValMatch.valProps {syms : List InitSymLeaf} {shrs : List InitShrLeaf} :
    ∀ {τ : Ty} {v : Val} {u_pl : LLBC.Val} {hv : DataVal},
      UnfoldedValMatch syms shrs τ v u_pl hv →
      (∀ ℓ, v.containsLoanShr ℓ = Bool.false) ∧
      (∀ ℓ, v.countLoanMut ℓ = 0) ∧
      v.activeLoansMutData = [] ∧
      v.activeBorrowsMutData = [] ∧
      valAllSymBs v = [] ∧
      (∀ σ τ', valContainsSymBWithTy v σ τ' = Bool.false) ∧
      activeLoanMutTys v = [] := by
  intro τ v u_pl hv h
  induction h with
  | sym _ _ _ _ _ =>
    exact ⟨fun _ => rfl, fun _ => rfl, rfl, rfl, rfl, fun _ _ => rfl, rfl⟩
  | pair _ _ ih₀ ih₁ =>
    exact ⟨fun ℓ => by simp [Val.containsLoanShr, ih₀.1 ℓ, ih₁.1 ℓ],
      fun ℓ => by simp [Val.countLoanMut, ih₀.2.1 ℓ, ih₁.2.1 ℓ],
      by simp [Val.activeLoansMutData, ih₀.2.2.1, ih₁.2.2.1],
      by simp [Val.activeBorrowsMutData, ih₀.2.2.2.1, ih₁.2.2.2.1],
      by simp [valAllSymBs, ih₀.2.2.2.2.1, ih₁.2.2.2.2.1],
      fun σ τ' => by simp [valContainsSymBWithTy, ih₀.2.2.2.2.2.1 σ τ', ih₁.2.2.2.2.2.1 σ τ'],
      by simp [activeLoanMutTys, ih₀.2.2.2.2.2.2, ih₁.2.2.2.2.2.2]⟩
  | borrowShr _ =>
    exact ⟨fun _ => rfl, fun _ => rfl, rfl, rfl, rfl, fun _ _ => rfl, rfl⟩

theorem UnfoldedValMatch.to_valMatchesLLBCShr {L : Loan → LLBC.Loan} {S : ShrCtx} {ρ : DataEnv}
    {S_sym : SymCtx} {syms : List InitSymLeaf} {shrs : List InitShrLeaf}
    (hρ : ∀ s ∈ syms, ρ.lookup? (.sym s.σ) = some s.hv)
    (hLS : ∀ e ∈ shrs, L e.ℓ_out = e.ℓ_pl ∧ S e.ℓ_out = some (e.u_pl, e.hv)) :
    ∀ {τ : Ty} {v : Val} {u_pl : LLBC.Val} {hv : DataVal},
      UnfoldedValMatch syms shrs τ v u_pl hv →
      ValMatchesLLBCShr L S ρ v u_pl hv S_sym := by
  intro τ v u_pl hv h
  induction h with
  | sym _ hunf hm hp hsz =>
    obtain ⟨s, hs, heq⟩ := List.mem_map.mp hm
    simp only [Prod.mk.injEq] at heq
    obtain ⟨rfl, _, rfl⟩ := heq
    exact ⟨hρ s hs, hp.to_shrPlainValTy_of_canUnfoldShared hunf, hsz⟩
  | pair _ _ ih₀ ih₁ => exact ⟨_, _, _, _, rfl, rfl, ih₀, ih₁⟩
  | borrowShr hm =>
    obtain ⟨e, he, heq⟩ := List.mem_map.mp hm
    simp only [Prod.mk.injEq] at heq
    obtain ⟨rfl, rfl, rfl, _⟩ := heq
    obtain ⟨hL, hS⟩ := hLS e he
    exact ⟨e.u_pl, by rw [hL], hS⟩

theorem evalValData_of_shr_match {Ω : State} {ρ : DataEnv}
    {syms : List InitSymLeaf} {shrs : List InitShrLeaf}
    (hρ : ∀ s ∈ syms, ρ.lookup? (.sym s.σ) = some s.hv)
    (hfsl : ∀ e ∈ shrs, Ω.findSharedLoanVal? e.ℓ_out = some e.v_in)
    (hmatch : ∀ e ∈ shrs,
      if e.isUnfolded then
        e.τ.hasBorrows = Bool.true ∧ e.τ.canUnfoldShared = Bool.true ∧
          TyMatchesLLBC e.τ e.u_pl e.hv ∧ e.u_pl.sizeof = e.τ.sizeof ∧
          UnfoldedValMatch syms shrs e.τ e.v_in e.u_pl e.hv
      else
        e.v_in = Val.mkSym e.σ e.τ ∧
          e.τ.flatMut = Bool.true ∧ e.τ.noRefInRef = Bool.true ∧ e.u_pl.sizeof = e.τ.sizeof ∧
          (e.σ, e.τ, e.hv) ∈ syms.map (fun s => (s.σ, s.τ, s.hv)) ∧
          (if e.τ.hasBorrows = Bool.true then
            SymTyMatchesShr e.τ e.u_pl e.hv ∧ e.τ.hasTopRef = Bool.false
          else ShrPlainValTy e.τ e.u_pl e.hv)) :
    ∀ e ∈ shrs, EvalValData Ω ρ e.v_in (some e.hv) := by
  suffices hgen : ∀ (n : Nat) (e : InitShrLeaf), e ∈ shrs → sizeOf e.τ ≤ n →
      EvalValData Ω ρ e.v_in (some e.hv) from
    fun e he => hgen (sizeOf e.τ) e he (Nat.le_refl _)
  intro n
  refine Nat.strongRecOn n (fun n ih_sz e he hsz => ?_)
  have hm := hmatch e he
  cases hu : e.isUnfolded
  · simp only [hu, Bool.false_eq_true, ↓reduceIte] at hm
    obtain ⟨hv_eq, _, _, _, hsym_m, _⟩ := hm
    obtain ⟨s, hs, hp⟩ := List.mem_map.mp hsym_m
    simp only [Prod.mk.injEq] at hp
    have hρ_s : ρ.lookup? (.sym e.σ) = some e.hv := hp.1.symm ▸ hp.2.2.symm ▸ hρ s hs
    rw [hv_eq]
    cases hbor : e.τ.hasBorrows <;> simp only [Val.mkSym, hbor]
    · rw [← hρ_s]; exact EvalValData.sym e.σ e.τ
    · rw [← hρ_s]; exact EvalValData.symB e.σ e.τ
  · simp only [hu, ↓reduceIte] at hm
    obtain ⟨_, _, _, _, huv⟩ := hm
    have go : ∀ {τ_c : Ty} {v : Val} {u : LLBC.Val} {hv : DataVal},
        UnfoldedValMatch syms shrs τ_c v u hv → sizeOf τ_c ≤ sizeOf e.τ →
        EvalValData Ω ρ v (some hv) := by
      intro τ_c v u hv huv hle
      induction huv with
      | sym _ _ hm _ _ =>
        obtain ⟨s, hs, hp⟩ := List.mem_map.mp hm
        simp only [Prod.mk.injEq] at hp
        have hlu := hρ s hs
        rw [hp.1, hp.2.2] at hlu
        rw [← hlu]
        exact EvalValData.sym _ _
      | @pair τ₀ τ₁ _ _ _ _ _ _ _ _ ih₀ ih₁ =>
        have hlt₀ : sizeOf τ₀ < sizeOf (Ty.pair τ₀ τ₁) := by simp; omega
        have hlt₁ : sizeOf τ₁ < sizeOf (Ty.pair τ₀ τ₁) := by simp; omega
        exact EvalValData.pair (ih₀ (Nat.le_trans (Nat.le_of_lt hlt₀) hle))
          (ih₁ (Nat.le_trans (Nat.le_of_lt hlt₁) hle))
      | @borrowShr ρ₀ τ_in _ _ _ hmem =>
        obtain ⟨e', he', heq⟩ := List.mem_map.mp hmem
        simp only [Prod.mk.injEq] at heq
        obtain ⟨rfl, _, rfl, rfl⟩ := heq
        have hlt : sizeOf e'.τ < n := by
          have hlt' : sizeOf e'.τ < sizeOf (Ty.ref ρ₀ e'.τ) := by simp; omega
          omega
        exact EvalValData.borrowShr e'.τ (hfsl e' he') (ih_sz (sizeOf e'.τ) hlt e' he' (Nat.le_refl _))
    exact go huv (Nat.le_refl _)

private theorem ownValLoanFrac_to_shrTokBag_of_unfolded {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {γt : LLBC.ThreadId} {L : Loan → LLBC.Loan} {S : ShrCtx}
    {ρ : DataEnv} {S_sym : SymCtx} {syms : List InitSymLeaf} {shrs : List InitShrLeaf}
    (hnd : (shrs.map InitShrLeaf.ℓ_out).Nodup) :
    ∀ {τ : Ty} {v : Val} {u_pl : LLBC.Val} {hv : DataVal} {f_bor f_loan : FracMap},
      UnfoldedValMatch syms shrs τ v u_pl hv →
      OwnValLoanFrac (GF := GF) γt L S ρ f_bor f_loan v u_pl hv S_sym ⊢
        shrTokBag γt L S f_bor (shrs.map InitShrLeaf.ℓ_out) := by
  intro τ v u_pl hv f_bor f_loan h
  induction h generalizing f_bor f_loan with
  | sym _ _ _ _ _ =>
    dsimp only [OwnValLoanFrac]
    iintro ⟨_, _, _, %hfb, _⟩
    rw [hfb]
    iapply shrTokBag_empty
  | pair _ _ ih₀ ih₁ =>
    dsimp only [OwnValLoanFrac]
    iintro ⟨%u₀, %u₁, %hv₀, %hv₁, %fb₀, %fb₁, %fl₀, %fl₁, ⟨%hu, %hhv, %hfb, _⟩, H₀, H₁⟩
    cases hu; cases hhv; rw [hfb]
    ihave Hb₀ := ih₀ $$ H₀
    ihave Hb₁ := ih₁ $$ H₁
    iapply (shrTokBag_add (GF := GF) γt L S fb₀ fb₁ (shrs.map InitShrLeaf.ℓ_out)).mpr
    iframe Hb₀ Hb₁
  | @borrowShr _ _ ℓ_out _ _ hmem =>
    dsimp only [OwnValLoanFrac]
    iintro ⟨%q, %a_pl, %u_s, %hv_s, ⟨_, %hS, %hhv, %hfb, _⟩, Hshr, Haddr⟩
    obtain ⟨e, he, heq⟩ := List.mem_map.mp hmem
    simp only [Prod.mk.injEq] at heq
    have hℓ_mem : ℓ_out ∈ shrs.map InitShrLeaf.ℓ_out :=
      heq.1 ▸ List.mem_map_of_mem he
    rw [hfb]
    iapply (shrTokBag_single (GF := GF) hℓ_mem hnd).mpr
    dsimp only [optShrTok]
    iexists a_pl, u_s, hv_s
    isplitl []; · ipureintro; exact hS
    iframe Hshr Haddr

/-- Complete pure leaf decomposition of a single parameter `(InitExtern, ProjOutput, TyMatchesLLBC, ShrTokMatch)`
    in Stage 1a. -/
structure InitParamBundle (τ : Ty) (A_ext : RegionVar → List Val × List AbsProj) (v_param : Val)
    (A_out : RegionVar → List Val × List AbsProj) (v_llbc : LLBC.Val) (hv : DataVal)
    (shrArgs : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val))
    (muts : List InitMutLeaf) (shrs : List InitShrLeaf) (syms : List InitSymLeaf)
    (symBs : List InitSymBLeaf) : Prop where
  shrArgs_perm : shrArgs.Perm
    ((shrs.map fun e => (e.ρ, e.ℓ_pl, e.q, e.u_pl)) ++ symBs.flatMap InitSymBLeaf.shrArgs)
  shr_match : ∀ e ∈ shrs,
    if e.isUnfolded then
      e.τ.hasBorrows = Bool.true ∧ e.τ.canUnfoldShared = Bool.true ∧
        TyMatchesLLBC e.τ e.u_pl e.hv ∧ e.u_pl.sizeof = e.τ.sizeof ∧
        UnfoldedValMatch syms shrs e.τ e.v_in e.u_pl e.hv
    else
      e.v_in = Val.mkSym e.σ e.τ ∧
        e.τ.flatMut = Bool.true ∧ e.τ.noRefInRef = Bool.true ∧ e.u_pl.sizeof = e.τ.sizeof ∧
        (e.σ, e.τ, e.hv) ∈ syms.map (fun s => (s.σ, s.τ, s.hv)) ∧
        (if e.τ.hasBorrows = Bool.true then
          SymTyMatchesShr e.τ e.u_pl e.hv ∧ e.τ.hasTopRef = Bool.false ∧
            ∃ b ∈ symBs, b.σ = e.σ ∧ b.τ = e.τ ∧ b.hv = e.hv ∧ b.real = .shared e.u_pl []
        else ShrPlainValTy e.τ e.u_pl e.hv)
  sym_ty : ∀ s ∈ syms, DataValHasTy s.hv (eraseTyData s.τ)
  symB_sub_syms : ∀ b ∈ symBs, (b.σ, b.τ, b.hv) ∈ syms.map fun s => (s.σ, s.τ, s.hv)
  mut_noBor : ∀ m ∈ muts, m.τ.hasBorrows = Bool.false
  mut_out : ∀ r, (A_out r).1.flatMap activeLoanMutTys =
    (muts.filter (fun m => m.ρ == r)).map fun m => (m.ℓ_out, m.τ)
  mut_ext : ∀ r, (A_ext r).1.flatMap activeBorrowMutTys =
    (muts.filter (fun m => m.ρ == r)).map fun m => (m.ℓ_ext, m.τ)
  mut_llbc : ∀ r, llbcLoansAt r τ v_llbc =
    (muts.filter (fun m => m.ρ == r)).map fun m => (m.ℓ_pl, m.τ)
  out_mem : ∀ r w, w ∈ (A_out r).1 ↔
    (∃ e ∈ shrs, e.ρ = r ∧ w = .loanShr e.ℓ_out e.v_in) ∨
    (∃ m ∈ muts, m.ρ = r ∧ w = .loanMut m.ℓ_out m.τ)
  ext_mem : ∀ r w, w ∈ (A_ext r).1 ↔
    (∃ e ∈ shrs, e.ρ = r ∧ w = .borrowShr e.ℓ_ext e.τ) ∨
    (∃ m ∈ muts, m.ρ = r ∧ w = .borrowMut m.ℓ_ext (.ignored m.τ))
  out_projs_eq : ∀ r, (A_out r).2 =
    (symBs.filter fun b => b.isOwned && b.τ.containsRegion r).map fun b => .projLoans b.σ b.τ [r]
  ext_projs_eq : ∀ r, (A_ext r).2 =
    (symBs.filter fun b => b.isOwned && b.τ.containsRegion r).map fun b => .projBorrows b.σ_ext b.τ [r]
  val_syms : ∀ σ τ', (σ, τ') ∈ valAllSymTys v_param → ∃ s ∈ syms, s.σ = σ ∧ s.τ = τ'
  sym_occurs : ∀ s ∈ syms, v_param.containsSym s.σ = Bool.true ∨ AbsMap.containsSym A_out s.σ
  muts_out_nodup : (muts.map InitMutLeaf.ℓ_out).Nodup
  shrs_out_nodup : (shrs.map InitShrLeaf.ℓ_out).Nodup
  shrs_ext_nodup : (shrs.map InitShrLeaf.ℓ_ext).Nodup
  muts_ext_nodup : (muts.map InitMutLeaf.ℓ_ext).Nodup
  out_mut_shr_disj : ∀ m ∈ muts, ∀ e ∈ shrs, m.ℓ_out ≠ e.ℓ_out
  ext_mut_shr_disj : ∀ m ∈ muts, ∀ e ∈ shrs, m.ℓ_ext ≠ e.ℓ_ext
  syms_nodup : (syms.map InitSymLeaf.σ).Nodup
  symBs_nodup : (symBs.map InitSymBLeaf.σ).Nodup
  symBs_ext_nodup : ((symBs.filter InitSymBLeaf.isOwned).map InitSymBLeaf.σ_ext).Nodup
  unfolded_val : τ.canUnfoldShared = Bool.true → UnfoldedValMatch syms shrs τ v_param v_llbc hv
  bind_syms_aux : ∀ (fuel : Nat) (As : List RegionAbs) (ρ : DataEnv),
    shrs.length ≤ fuel →
    (∀ e ∈ shrs, As.findSome? (fun A => A.vals.findSome? (Val.findSharedLoan? e.ℓ_out)) =
      some e.v_in) →
    (∀ s ∈ syms, (bindValSymsData (v_param.expandShrLoansAux As fuel) hv ρ).lookup? (.sym s.σ) = some s.hv) ∧
    (∀ y, (∀ s ∈ syms, y ≠ .sym s.σ) →
      (bindValSymsData (v_param.expandShrLoansAux As fuel) hv ρ).lookup? y = ρ.lookup? y)
  valAllSymBs_perm_aux : ∀ (fuel : Nat) (As : List RegionAbs),
    shrs.length ≤ fuel →
    (∀ e ∈ shrs, As.findSome? (fun A => A.vals.findSome? (Val.findSharedLoan? e.ℓ_out)) =
      some e.v_in) →
    (valAllSymBs (v_param.expandShrLoansAux As fuel)).Perm (symBs.map InitSymBLeaf.σ)
  projBorrows_len : ∀ r, ((A_ext r).2.filterMap AbsProj.projBorrowsSlotData?).length =
    (llbcMutProjSlotsAt r τ v_llbc).length

private theorem shrs_length_le_absListLoanShrCount
    {shrs : List InitShrLeaf} {As : List RegionAbs}
    (hnd : (shrs.map InitShrLeaf.ℓ_out).Nodup)
    (hexp : ∀ e ∈ shrs, As.findSome? (fun A => A.vals.findSome? (Val.findSharedLoan? e.ℓ_out)) =
      some e.v_in) :
    shrs.length ≤ absListLoanShrCount As := by
  have hnd_ls : (shrs.map InitShrLeaf.ℓ_out).Nodup := hnd
  have hmem : ∀ ℓ ∈ shrs.map InitShrLeaf.ℓ_out,
      ∃ A ∈ As, ∃ z ∈ A.vals, z.containsLoanShr ℓ = Bool.true := by
    intro ℓ hℓ
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hℓ
    have hf := hexp e he
    obtain ⟨l₁, A, l₂, rfl, hfA, _⟩ := List.findSome?_eq_some_iff.mp hf
    obtain ⟨m₁, z, m₂, hz_eq, hfz, _⟩ := List.findSome?_eq_some_iff.mp hfA
    have hA : A ∈ l₁ ++ A :: l₂ := List.mem_append_right _ (.head _)
    have hz : z ∈ A.vals := hz_eq ▸ List.mem_append_right _ (.head _)
    exact ⟨A, hA, z, hz, Val.containsLoanShr_of_findSharedLoan? hfz⟩
  simpa using absListLoanShrCount_ge_of_nodup_loans hnd_ls hmem

theorem InitParamBundle.bind_syms
    {τ : Ty} {A_ext : RegionVar → List Val × List AbsProj} {v_param : Val}
    {A_out : RegionVar → List Val × List AbsProj} {v_llbc : LLBC.Val} {hv : DataVal}
    {shrArgs : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val)}
    {muts : List InitMutLeaf} {shrs : List InitShrLeaf} {syms : List InitSymLeaf}
    {symBs : List InitSymBLeaf}
    (hb : InitParamBundle τ A_ext v_param A_out v_llbc hv shrArgs muts shrs syms symBs)
    (As : List RegionAbs) (ρ : DataEnv)
    (hexp : ∀ e ∈ shrs, As.findSome? (fun A => A.vals.findSome? (Val.findSharedLoan? e.ℓ_out)) =
      some e.v_in) :
    (∀ s ∈ syms, (bindValSymsData (v_param.expandShrLoans As) hv ρ).lookup? (.sym s.σ) = some s.hv) ∧
    (∀ y, (∀ s ∈ syms, y ≠ .sym s.σ) →
      (bindValSymsData (v_param.expandShrLoans As) hv ρ).lookup? y = ρ.lookup? y) :=
  hb.bind_syms_aux (absListLoanShrCount As + 1) As ρ
    (Nat.le_trans (shrs_length_le_absListLoanShrCount hb.shrs_out_nodup hexp) (Nat.le_succ _)) hexp

theorem InitParamBundle.valAllSymBs_perm
    {τ : Ty} {A_ext : RegionVar → List Val × List AbsProj} {v_param : Val}
    {A_out : RegionVar → List Val × List AbsProj} {v_llbc : LLBC.Val} {hv : DataVal}
    {shrArgs : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val)}
    {muts : List InitMutLeaf} {shrs : List InitShrLeaf} {syms : List InitSymLeaf}
    {symBs : List InitSymBLeaf}
    (hb : InitParamBundle τ A_ext v_param A_out v_llbc hv shrArgs muts shrs syms symBs)
    (As : List RegionAbs)
    (hexp : ∀ e ∈ shrs, As.findSome? (fun A => A.vals.findSome? (Val.findSharedLoan? e.ℓ_out)) =
      some e.v_in) :
    (valAllSymBs (v_param.expandShrLoans As)).Perm (symBs.map InitSymBLeaf.σ) :=
  hb.valAllSymBs_perm_aux (absListLoanShrCount As + 1) As
    (Nat.le_trans (shrs_length_le_absListLoanShrCount hb.shrs_out_nodup hexp) (Nat.le_succ _)) hexp

private theorem InitParamBundle.out_loan_occurs
    {τ : Ty} {A_ext : RegionVar → List Val × List AbsProj} {v_param : Val}
    {A_out : RegionVar → List Val × List AbsProj} {v_llbc : LLBC.Val} {hv : DataVal}
    {shrArgs : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val)}
    {muts : List InitMutLeaf} {shrs : List InitShrLeaf} {syms : List InitSymLeaf}
    {symBs : List InitSymBLeaf}
    (hb : InitParamBundle τ A_ext v_param A_out v_llbc hv shrArgs muts shrs syms symBs) :
    (∀ e ∈ shrs, AbsMap.containsLoan A_out e.ℓ_out) ∧
    (∀ m ∈ muts, AbsMap.containsLoan A_out m.ℓ_out) ∧
    (∀ e ∈ shrs, AbsMap.containsLoan A_ext e.ℓ_ext) ∧
    (∀ m ∈ muts, AbsMap.containsLoan A_ext m.ℓ_ext) :=
  ⟨fun e he => ⟨e.ρ, .inl ⟨.loanShr e.ℓ_out e.v_in,
      (hb.out_mem e.ρ _).mpr (.inl ⟨e, he, rfl, rfl⟩), by simp [Val.containsLoan]⟩⟩,
   fun m hm => ⟨m.ρ, .inl ⟨.loanMut m.ℓ_out m.τ,
      (hb.out_mem m.ρ _).mpr (.inr ⟨m, hm, rfl, rfl⟩), by simp [Val.containsLoan]⟩⟩,
   fun e he => ⟨e.ρ, .inl ⟨.borrowShr e.ℓ_ext e.τ,
      (hb.ext_mem e.ρ _).mpr (.inl ⟨e, he, rfl, rfl⟩), by simp [Val.containsLoan]⟩⟩,
   fun m hm => ⟨m.ρ, .inl ⟨.borrowMut m.ℓ_ext (.ignored m.τ),
      (hb.ext_mem m.ρ _).mpr (.inr ⟨m, hm, rfl, rfl⟩), by simp [Val.containsLoan]⟩⟩⟩

private theorem InitParamBundle.of_symbolic {Ω_e : State} {τ : Ty} {σ : SymId}
    {A_ext : RegionVar → List Val × List AbsProj} {v_llbc : LLBC.Val} {hv : DataVal}
    {shrArgs : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val)}
    (hnb : τ.hasBorrows = Bool.false) (hext : InitExtern Ω_e τ A_ext)
    (htm : TyMatchesLLBC τ v_llbc hv)
    (hsm : ShrTokMatch shrArgs (llbcShrLeaves τ v_llbc hv)) :
    InitParamBundle τ A_ext (.sym σ τ) (fun _ => ([], [])) v_llbc hv shrArgs [] [] [⟨σ, τ, hv⟩] [] := by
  have hp := htm.inv_plain hnb
  rw [llbcShrLeaves_eq_nil_of_hasBorrows_false hnb, ShrTokMatch.nil_iff] at hsm; subst hsm
  have hae := InitExtern.inv_empty_of_hasBorrows_false hnb hext
  refine ⟨.nil, (by nofun), ?_, (by nofun), (by nofun), fun _ => rfl,
    fun r => by simp [hae r], fun _ => llbcLoansAt_eq_nil_of_hasBorrows_false hnb,
    fun _ _ => by simp, fun r _ => by simp [hae r], fun _ => rfl, fun r => by simp [hae r],
    fun σ' τ' h => ?_, fun s hs => ?_, .nil, .nil, .nil, .nil,
    (by nofun), (by nofun), by simp, by simp, by simp,
    fun hunf => UnfoldedValMatch.sym hnb hunf (.head _) hp hp.sizeof_eq,
    fun fuel As ρ _ _ => ?_, fun _ _ _ _ => by simp [valAllSymBs], fun r => ?_⟩
  · intro s hs; simp only [List.mem_singleton] at hs; subst hs; exact hp.valHasType
  · simp only [valAllSymTys, List.mem_singleton] at h; cases h; exact ⟨_, .head _, rfl, rfl⟩
  · simp only [List.mem_singleton] at hs; subst hs; exact .inl (by simp [Val.containsSym])
  · refine ⟨fun s hs => ?_, fun y hy => ?_⟩
    · simp only [List.mem_singleton] at hs; subst hs
      simp [bindValSymsData, DataEnv.lookup?_set]
    · have hne : y ≠ .sym σ := hy _ (.head _)
      simp [bindValSymsData, DataEnv.lookup?_set, hne]
  · rw [hae r, llbcMutProjSlotsAt_eq_nil_of_hasProjTy_false _ (Ty.hasProjTy_eq_false_of_hasBorrows_false hnb)]
    rfl

private theorem InitParamBundle.of_pair {τ₀ τ₁ : Ty} {v₀ v₁ : Val}
    {A_ext A₀_e A₁_e A₀ A₁ : RegionVar → List Val × List AbsProj}
    {v₀_l v₁_l : LLBC.Val} {hv₀ hv₁ : DataVal}
    {xs₀ xs₁ : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val)}
    {m₀ m₁ : List InitMutLeaf} {sh₀ sh₁ : List InitShrLeaf} {sy₀ sy₁ : List InitSymLeaf}
    {sb₀ sb₁ : List InitSymBLeaf}
    (hext_eq : ∀ r, A_ext r = ((A₀_e r).1 ++ (A₁_e r).1, (A₀_e r).2 ++ (A₁_e r).2))
    (hdisj_e : DisjAbsLoan A₀_e A₁_e) (hdisj_es : DisjAbsSym A₀_e A₁_e)
    (hdisj_o : DisjProjOutput v₀ A₀ v₁ A₁)
    (hb₀ : InitParamBundle τ₀ A₀_e v₀ A₀ v₀_l hv₀ xs₀ m₀ sh₀ sy₀ sb₀)
    (hb₁ : InitParamBundle τ₁ A₁_e v₁ A₁ v₁_l hv₁ xs₁ m₁ sh₁ sy₁ sb₁) :
    InitParamBundle (.pair τ₀ τ₁) A_ext (.pair v₀ v₁)
      (fun r => ((A₀ r).1 ++ (A₁ r).1, (A₀ r).2 ++ (A₁ r).2))
      (.pair v₀_l v₁_l) (.pair hv₀ hv₁) (xs₀ ++ xs₁)
      (m₀ ++ m₁) (sh₀ ++ sh₁) (sy₀ ++ sy₁) (sb₀ ++ sb₁) := by
  obtain ⟨hso₀, hmo₀, hse₀, hme₀⟩ := hb₀.out_loan_occurs
  obtain ⟨hso₁, hmo₁, hse₁, hme₁⟩ := hb₁.out_loan_occurs
  have hsy_disj : ∀ s₀ ∈ sy₀, ∀ s₁ ∈ sy₁, s₀.σ ≠ s₁.σ := fun s₀ hs₀ s₁ hs₁ heq => by
    have hd := hdisj_o.1 s₀.σ (hb₀.sym_occurs s₀ hs₀)
    rcases hb₁.sym_occurs s₁ hs₁ with hc | ha
    · rw [← heq, hd.1] at hc; cases hc
    · exact hd.2 (heq ▸ ha)
  refine ⟨?_, ?_,
    fun s hs => (List.mem_append.mp hs).elim (hb₀.sym_ty s) (hb₁.sym_ty s),
    fun b hb => (List.mem_append.mp hb).elim
      (fun h => by rw [List.map_append]; exact List.mem_append_left _ (hb₀.symB_sub_syms b h))
      (fun h => by rw [List.map_append]; exact List.mem_append_right _ (hb₁.symB_sub_syms b h)),
    fun m hm => (List.mem_append.mp hm).elim (hb₀.mut_noBor m) (hb₁.mut_noBor m),
    fun r => by simp [List.filter_append, hb₀.mut_out r, hb₁.mut_out r],
    fun r => by simp [hext_eq r, List.filter_append, hb₀.mut_ext r, hb₁.mut_ext r],
    fun r => by simp [llbcLoansAt, List.filter_append, hb₀.mut_llbc r, hb₁.mut_llbc r],
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    fun fuel As ρ hlen hexp => ?_, fun fuel As hlen hexp => ?_, fun r => ?_⟩
  · refine (List.Perm.append hb₀.shrArgs_perm hb₁.shrArgs_perm).trans ?_
    rw [List.map_append, List.flatMap_append]
    simp only [List.append_assoc]
    exact .append .rfl (List.perm_append_comm.trans
      (by simp only [List.append_assoc]; exact .append .rfl List.perm_append_comm))
  · intro e he
    rcases List.mem_append.mp he with h | h
    · have hm := hb₀.shr_match e h
      cases hu : e.isUnfolded <;> simp only [hu, Bool.false_eq_true, ↓reduceIte] at hm ⊢
      · obtain ⟨hvin, hf, hnr, hsz, hmem, hm⟩ := hm
        refine ⟨hvin, hf, hnr, hsz, by rw [List.map_append]; exact List.mem_append_left _ hmem, ?_⟩
        cases htb : e.τ.hasBorrows
        · simp only [htb, Bool.false_eq_true, ↓reduceIte] at hm ⊢; exact hm
        · simp only [htb, ↓reduceIte] at hm ⊢
          obtain ⟨hs, htr, b, hb, hb_rest⟩ := hm
          exact ⟨hs, htr, b, List.mem_append_left _ hb, hb_rest⟩
      · obtain ⟨hbor, hunf, htm, hsz, huv⟩ := hm
        refine ⟨hbor, hunf, htm, hsz, UnfoldedValMatch.mono (fun _ => List.mem_append_left _) ?_ huv⟩
        intro x hx; rw [List.map_append]; exact List.mem_append_left _ hx
    · have hm := hb₁.shr_match e h
      cases hu : e.isUnfolded <;> simp only [hu, Bool.false_eq_true, ↓reduceIte] at hm ⊢
      · obtain ⟨hvin, hf, hnr, hsz, hmem, hm⟩ := hm
        refine ⟨hvin, hf, hnr, hsz, by rw [List.map_append]; exact List.mem_append_right _ hmem, ?_⟩
        cases htb : e.τ.hasBorrows
        · simp only [htb, Bool.false_eq_true, ↓reduceIte] at hm ⊢; exact hm
        · simp only [htb, ↓reduceIte] at hm ⊢
          obtain ⟨hs, htr, b, hb, hb_rest⟩ := hm
          exact ⟨hs, htr, b, List.mem_append_right _ hb, hb_rest⟩
      · obtain ⟨hbor, hunf, htm, hsz, huv⟩ := hm
        refine ⟨hbor, hunf, htm, hsz, UnfoldedValMatch.mono (fun _ => List.mem_append_right _) ?_ huv⟩
        intro x hx; rw [List.map_append]; exact List.mem_append_right _ hx
  · intro r w; rw [List.mem_append, hb₀.out_mem r w, hb₁.out_mem r w]
    constructor
    · rintro ((⟨e, h, hr, hw⟩ | ⟨m, h, hr, hw⟩) | (⟨e, h, hr, hw⟩ | ⟨m, h, hr, hw⟩))
      · exact .inl ⟨e, List.mem_append_left _ h, hr, hw⟩
      · exact .inr ⟨m, List.mem_append_left _ h, hr, hw⟩
      · exact .inl ⟨e, List.mem_append_right _ h, hr, hw⟩
      · exact .inr ⟨m, List.mem_append_right _ h, hr, hw⟩
    · rintro (⟨e, he, hr, hw⟩ | ⟨m, hm, hr, hw⟩)
      · exact (List.mem_append.mp he).elim (fun h => .inl (.inl ⟨e, h, hr, hw⟩)) (fun h => .inr (.inl ⟨e, h, hr, hw⟩))
      · exact (List.mem_append.mp hm).elim (fun h => .inl (.inr ⟨m, h, hr, hw⟩)) (fun h => .inr (.inr ⟨m, h, hr, hw⟩))
  · intro r w; rw [hext_eq r]; dsimp only
    rw [List.mem_append, hb₀.ext_mem r w, hb₁.ext_mem r w]
    constructor
    · rintro ((⟨e, h, hr, hw⟩ | ⟨m, h, hr, hw⟩) | (⟨e, h, hr, hw⟩ | ⟨m, h, hr, hw⟩))
      · exact .inl ⟨e, List.mem_append_left _ h, hr, hw⟩
      · exact .inr ⟨m, List.mem_append_left _ h, hr, hw⟩
      · exact .inl ⟨e, List.mem_append_right _ h, hr, hw⟩
      · exact .inr ⟨m, List.mem_append_right _ h, hr, hw⟩
    · rintro (⟨e, he, hr, hw⟩ | ⟨m, hm, hr, hw⟩)
      · exact (List.mem_append.mp he).elim (fun h => .inl (.inl ⟨e, h, hr, hw⟩)) (fun h => .inr (.inl ⟨e, h, hr, hw⟩))
      · exact (List.mem_append.mp hm).elim (fun h => .inl (.inr ⟨m, h, hr, hw⟩)) (fun h => .inr (.inr ⟨m, h, hr, hw⟩))
  · intro r; simp [List.filter_append, List.map_append, hb₀.out_projs_eq r, hb₁.out_projs_eq r]
  · intro r; simp [hext_eq r, List.filter_append, List.map_append, hb₀.ext_projs_eq r, hb₁.ext_projs_eq r]
  · intro σ τ' hv_m
    rcases List.mem_append.mp (by simpa [valAllSymTys] using hv_m) with h₀ | h₁
    · obtain ⟨s, hs, h1, h2⟩ := hb₀.val_syms σ τ' h₀; exact ⟨s, List.mem_append_left _ hs, h1, h2⟩
    · obtain ⟨s, hs, h1, h2⟩ := hb₁.val_syms σ τ' h₁; exact ⟨s, List.mem_append_right _ hs, h1, h2⟩
  · intro s hs; rcases List.mem_append.mp hs with h₀ | h₁
    · exact (hb₀.sym_occurs s h₀).elim (fun hc => .inl (by simp [Val.containsSym, hc]))
        (fun ⟨r, hr⟩ => .inr ⟨r, hr.elim
          (fun ⟨w, hw, hc⟩ => .inl ⟨w, List.mem_append_left _ hw, hc⟩)
          (fun ⟨p, hp, hc⟩ => .inr ⟨p, List.mem_append_left _ hp, hc⟩)⟩)
    · exact (hb₁.sym_occurs s h₁).elim (fun hc => .inl (by simp [Val.containsSym, hc]))
        (fun ⟨r, hr⟩ => .inr ⟨r, hr.elim
          (fun ⟨w, hw, hc⟩ => .inl ⟨w, List.mem_append_right _ hw, hc⟩)
          (fun ⟨p, hp, hc⟩ => .inr ⟨p, List.mem_append_right _ hp, hc⟩)⟩)
  · rw [List.map_append, List.nodup_append]
    refine ⟨hb₀.muts_out_nodup, hb₁.muts_out_nodup, fun _ ha _ hb heq => ?_⟩
    obtain ⟨a, ha_m, rfl⟩ := List.mem_map.mp ha; obtain ⟨b, hb_m, rfl⟩ := List.mem_map.mp hb
    exact (hdisj_o.2 a.ℓ_out (.inr (hmo₀ a ha_m))).2 (heq ▸ hmo₁ b hb_m)
  · rw [List.map_append, List.nodup_append]
    refine ⟨hb₀.shrs_out_nodup, hb₁.shrs_out_nodup, fun _ ha _ hb heq => ?_⟩
    obtain ⟨a, ha_m, rfl⟩ := List.mem_map.mp ha; obtain ⟨b, hb_m, rfl⟩ := List.mem_map.mp hb
    exact (hdisj_o.2 a.ℓ_out (.inr (hso₀ a ha_m))).2 (heq ▸ hso₁ b hb_m)
  · rw [List.map_append, List.nodup_append]
    refine ⟨hb₀.shrs_ext_nodup, hb₁.shrs_ext_nodup, fun _ ha _ hb heq => ?_⟩
    obtain ⟨a, ha_m, rfl⟩ := List.mem_map.mp ha; obtain ⟨b, hb_m, rfl⟩ := List.mem_map.mp hb
    exact hdisj_e a.ℓ_ext (hse₀ a ha_m) (heq ▸ hse₁ b hb_m)
  · rw [List.map_append, List.nodup_append]
    refine ⟨hb₀.muts_ext_nodup, hb₁.muts_ext_nodup, fun _ ha _ hb heq => ?_⟩
    obtain ⟨a, ha_m, rfl⟩ := List.mem_map.mp ha; obtain ⟨b, hb_m, rfl⟩ := List.mem_map.mp hb
    exact hdisj_e a.ℓ_ext (hme₀ a ha_m) (heq ▸ hme₁ b hb_m)
  · intro m hm e he heq
    rcases List.mem_append.mp hm with hm₀ | hm₁ <;> rcases List.mem_append.mp he with he₀ | he₁
    · exact hb₀.out_mut_shr_disj m hm₀ e he₀ heq
    · exact (hdisj_o.2 m.ℓ_out (.inr (hmo₀ m hm₀))).2 (heq ▸ hso₁ e he₁)
    · exact (hdisj_o.2 e.ℓ_out (.inr (hso₀ e he₀))).2 (heq.symm ▸ hmo₁ m hm₁)
    · exact hb₁.out_mut_shr_disj m hm₁ e he₁ heq
  · intro m hm e he heq
    rcases List.mem_append.mp hm with hm₀ | hm₁ <;> rcases List.mem_append.mp he with he₀ | he₁
    · exact hb₀.ext_mut_shr_disj m hm₀ e he₀ heq
    · exact hdisj_e m.ℓ_ext (hme₀ m hm₀) (heq ▸ hse₁ e he₁)
    · exact hdisj_e e.ℓ_ext (hse₀ e he₀) (heq.symm ▸ hme₁ m hm₁)
    · exact hb₁.ext_mut_shr_disj m hm₁ e he₁ heq
  · rw [List.map_append, List.nodup_append]
    refine ⟨hb₀.syms_nodup, hb₁.syms_nodup, fun _ ha _ hb heq => ?_⟩
    obtain ⟨a, ha_m, rfl⟩ := List.mem_map.mp ha; obtain ⟨b, hb_m, rfl⟩ := List.mem_map.mp hb
    exact hsy_disj a ha_m b hb_m heq
  · rw [List.map_append, List.nodup_append]
    refine ⟨hb₀.symBs_nodup, hb₁.symBs_nodup, fun _ ha _ hb heq => ?_⟩
    obtain ⟨a, ha_m, rfl⟩ := List.mem_map.mp ha; obtain ⟨b, hb_m, rfl⟩ := List.mem_map.mp hb
    obtain ⟨sa, hsa_m, hsa_eq⟩ := List.mem_map.mp (hb₀.symB_sub_syms a ha_m)
    obtain ⟨sb, hsb_m, hsb_eq⟩ := List.mem_map.mp (hb₁.symB_sub_syms b hb_m)
    exact hsy_disj sa hsa_m sb hsb_m
      ((congrArg Prod.fst hsa_eq).trans (heq.trans (congrArg Prod.fst hsb_eq).symm))
  · rw [List.filter_append, List.map_append, List.nodup_append]
    refine ⟨hb₀.symBs_ext_nodup, hb₁.symBs_ext_nodup, fun _ ha _ hb heq => ?_⟩
    subst heq
    obtain ⟨a, ha_f, rfl⟩ := List.mem_map.mp ha
    obtain ⟨b, hb_f, heq_ext⟩ := List.mem_map.mp hb
    obtain ⟨ha_m, ha_own⟩ := List.mem_filter.mp ha_f
    obtain ⟨hb_m, hb_own⟩ := List.mem_filter.mp hb_f
    obtain ⟨ra, hra⟩ := Ty.exists_containsRegion_of_hasBorrows a.hasBorrows
    obtain ⟨rb, hrb⟩ := Ty.exists_containsRegion_of_hasBorrows b.hasBorrows
    have hc_a : AbsMap.containsSym A₀_e a.σ_ext :=
      ⟨ra, .inr ⟨.projBorrows a.σ_ext a.τ [ra],
        by rw [hb₀.ext_projs_eq ra]; exact List.mem_map.mpr ⟨a, List.mem_filter.mpr ⟨ha_m, by simp [ha_own, hra]⟩, rfl⟩,
        by simp [AbsProj.containsSym]⟩⟩
    have hc_b : AbsMap.containsSym A₁_e a.σ_ext :=
      ⟨rb, .inr ⟨.projBorrows b.σ_ext b.τ [rb],
        by rw [hb₁.ext_projs_eq rb]; exact List.mem_map.mpr ⟨b, List.mem_filter.mpr ⟨hb_m, by simp [hb_own, hrb]⟩, rfl⟩,
        by simp [AbsProj.containsSym, heq_ext]⟩⟩
    exact (hdisj_es a.σ_ext hc_a) hc_b
  · intro hunf
    simp only [Ty.canUnfoldShared, Bool.and_eq_true] at hunf
    exact .pair
      (UnfoldedValMatch.mono (fun _ => List.mem_append_left _)
        (fun x hx => by rw [List.map_append]; exact List.mem_append_left _ hx) (hb₀.unfolded_val hunf.1))
      (UnfoldedValMatch.mono (fun _ => List.mem_append_right _)
        (fun x hx => by rw [List.map_append]; exact List.mem_append_right _ hx) (hb₁.unfolded_val hunf.2))
  · simp only [List.length_append] at hlen
    have hb_s₀ := hb₀.bind_syms_aux fuel As ρ (by omega) (fun e he => hexp e (List.mem_append_left _ he))
    have hb_s₁ := hb₁.bind_syms_aux fuel As (bindValSymsData (v₀.expandShrLoansAux As fuel) hv₀ ρ)
      (by omega) (fun e he => hexp e (List.mem_append_right _ he))
    simp only [Val.expandShrLoansAux_pair, bindValSymsData]
    refine ⟨fun s hs => ?_, fun y hy => ?_⟩
    · rcases List.mem_append.mp hs with hs₀ | hs₁
      · rw [hb_s₁.2 (.sym s.σ) (fun s₁ hs₁ h => hsy_disj s hs₀ s₁ hs₁ (VarKey.sym.inj h))]
        exact hb_s₀.1 s hs₀
      · exact hb_s₁.1 s hs₁
    · rw [hb_s₁.2 y (fun s₁ hs₁ => hy s₁ (List.mem_append_right _ hs₁)),
        hb_s₀.2 y (fun s₀ hs₀ => hy s₀ (List.mem_append_left _ hs₀))]
  · simp only [List.length_append] at hlen
    simp only [Val.expandShrLoansAux_pair, valAllSymBs, List.map_append]
    exact List.Perm.append
      (hb₀.valAllSymBs_perm_aux fuel As (by omega) (fun e he => hexp e (List.mem_append_left _ he)))
      (hb₁.valAllSymBs_perm_aux fuel As (by omega) (fun e he => hexp e (List.mem_append_right _ he)))
  · simp [hext_eq r, List.filterMap_append, llbcMutProjSlotsAt, hb₀.projBorrows_len r, hb₁.projBorrows_len r]

private theorem InitParamBundle.of_mut {Ω_e : State} {ρ₀ : RegionVar} {τ : Ty} {σ : SymId} {ℓ_out : Loan}
    {A_ext : RegionVar → List Val × List AbsProj} {v_llbc : LLBC.Val} {hv : DataVal}
    {shrArgs : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val)}
    (hnb : τ.hasBorrows = Bool.false) (hext : InitExtern Ω_e (.refMut ρ₀ τ) A_ext)
    (htm : TyMatchesLLBC (.refMut ρ₀ τ) v_llbc hv)
    (hsm : ShrTokMatch shrArgs (llbcShrLeaves (.refMut ρ₀ τ) v_llbc hv)) :
    ∃ (ℓ_ext : Loan) (ℓ_pl : LLBC.Loan) (_ : LLBC.Val),
      InitParamBundle (.refMut ρ₀ τ) A_ext (.borrowMut ℓ_out (.sym σ τ))
        (fun r => (if r == ρ₀ then [.loanMut ℓ_out τ] else [], [])) v_llbc hv shrArgs
        [⟨ρ₀, ℓ_out, ℓ_ext, ℓ_pl, τ⟩] [] [⟨σ, τ, hv⟩] [] := by
  obtain ⟨ℓ_ext, _, _, hAe_eq⟩ := InitExtern.inv_mut hext
  obtain ⟨ℓ_pl, v_in, rfl, hp⟩ := htm.inv_mut_plain hnb
  have hnr := Ty.hasRef_eq_false_of_hasBorrows_false hnb
  dsimp only [llbcShrLeaves] at hsm
  simp only [hnr, Bool.false_eq_true, ↓reduceIte, ShrTokMatch.nil_iff] at hsm
  subst hsm
  refine ⟨ℓ_ext, ℓ_pl, v_in, .nil, (by nofun), ?_, (by nofun), ?_, fun r => ?_, fun r => ?_,
    fun r => ?_, fun r w => ?_, fun r w => ?_, fun _ => rfl, fun r => by rw [hAe_eq r]; split <;> rfl,
    fun σ' τ' h => ?_, fun s hs => ?_, by simp, .nil, .nil, by simp,
    (by nofun), (by nofun), by simp, by simp, by simp,
    fun hunf => by simp [Ty.canUnfoldShared] at hunf,
    fun fuel As ρ _ _ => ?_, fun _ _ _ _ => by simp [valAllSymBs],
    fun r => by rw [hAe_eq r]; split <;> rfl⟩
  · intro s hs; simp only [List.mem_singleton] at hs; subst hs; exact hp.valHasType
  · intro m hm; simp only [List.mem_singleton] at hm; subst hm; exact hnb
  · by_cases hr : r == ρ₀
    · have hr' : (ρ₀ == r) = Bool.true := beq_iff_eq.mpr (beq_iff_eq.mp hr).symm
      simp [hr, hr', activeLoanMutTys]
    · have hr' : (ρ₀ == r) = Bool.false := beq_false_of_ne fun heq => hr (beq_iff_eq.mpr heq.symm)
      simp [hr, hr']
  · rw [hAe_eq r]
    by_cases hr : r == ρ₀
    · have hr' : (ρ₀ == r) = Bool.true := beq_iff_eq.mpr (beq_iff_eq.mp hr).symm
      simp [hr, hr', activeBorrowMutTys, Val.ty]
    · have hr' : (ρ₀ == r) = Bool.false := beq_false_of_ne fun heq => hr (beq_iff_eq.mpr heq.symm)
      simp [hr, hr']
  · by_cases hr : ρ₀ == r <;> simp [llbcLoansAt, hr]
  · by_cases hr : r == ρ₀
    · have h_eq : r = ρ₀ := beq_iff_eq.mp hr; subst h_eq; simp
    · have h_ne : ρ₀ ≠ r := fun heq => hr (beq_iff_eq.mpr heq.symm); simp [hr, h_ne]
  · rw [hAe_eq r]
    by_cases hr : r == ρ₀
    · have h_eq : r = ρ₀ := beq_iff_eq.mp hr; subst h_eq; simp
    · have h_ne : ρ₀ ≠ r := fun heq => hr (beq_iff_eq.mpr heq.symm); simp [hr, h_ne]
  · simp only [valAllSymTys, List.mem_singleton] at h; cases h; exact ⟨_, .head _, rfl, rfl⟩
  · simp only [List.mem_singleton] at hs; subst hs; exact .inl (by simp [Val.containsSym])
  · refine ⟨fun s hs => ?_, fun y hy => ?_⟩
    · simp only [List.mem_singleton] at hs; subst hs
      simp [bindValSymsData, DataEnv.lookup?_set]
    · have hne : y ≠ .sym σ := hy _ (.head _)
      simp [bindValSymsData, DataEnv.lookup?_set, hne]

private theorem InitParamBundle.of_shared_aux {Ω_e : State} {ρ₀ : RegionVar} {τ : Ty} {σ : SymId} {ℓ_out : Loan}
    (hflat : τ.flatMut = Bool.true) (hnoRefInRef : τ.noRefInRef = Bool.true) (hnoTopRef : τ.hasTopRef = Bool.false)
    {A_ext : RegionVar → List Val × List AbsProj} {v_llbc : LLBC.Val} {hv : DataVal}
    {shrArgs : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val)}
    (hext : InitExtern Ω_e (.ref ρ₀ τ) A_ext)
    (htm : TyMatchesLLBC (.ref ρ₀ τ) v_llbc hv)
    (hsm : ShrTokMatch shrArgs (llbcShrLeaves (.ref ρ₀ τ) v_llbc hv)) :
    ∃ (ℓ_ext : Loan) (ℓ_pl : LLBC.Loan) (q : PosFrac) (u_pl : LLBC.Val) (symBs : List InitSymBLeaf),
      (if τ.hasBorrows = Bool.true then
        SymTyMatchesShr τ u_pl hv ∧
          ∃ (hbor : τ.hasBorrows = Bool.true) (hsym_shr : SymTyMatchesShr τ u_pl hv) (hsz : u_pl.sizeof = τ.sizeof),
            symBs = [⟨σ, 0, τ, hv, .shared u_pl [], [], false, hnoRefInRef, hflat, hbor,
              ⟨hnoTopRef, rfl, rfl, hsym_shr, hsz, rfl⟩⟩]
      else ShrPlainValTy τ u_pl hv ∧ u_pl.sizeof = τ.sizeof ∧ symBs = []) ∧
      InitParamBundle (.ref ρ₀ τ) A_ext (.borrowShr ℓ_out τ)
        (fun r => (if r == ρ₀ then [.loanShr ℓ_out (Val.mkSym σ τ)] else [], [])) v_llbc hv shrArgs
        [] [⟨ρ₀, ℓ_out, ℓ_ext, ℓ_pl, q, u_pl, hv, σ, τ, Val.mkSym σ τ, Bool.true, Bool.false⟩]
        [⟨σ, τ, hv⟩] symBs := by
  obtain ⟨ℓ_ext, _, hAe_eq⟩ := InitExtern.inv_shared hnoTopRef hext
  obtain ⟨ℓ_pl, rfl, _⟩ := htm.inv_shr_ref
  have hnr : τ.hasRef = Bool.false := hasRef_eq_false_of_hasTopRef_false_of_flatMut hnoTopRef hflat
  dsimp only [llbcShrLeaves] at hsm
  cases shrArgs with
  | nil => simp at hsm
  | cons x rest =>
    rcases x with ⟨r_x, ℓ_x, q, u_pl⟩
    rw [ShrTokMatch_cons_cons] at hsm
    rcases hsm with ⟨hr_eq, hℓ_eq, hp, hsz, htail⟩
    simp only [hnr, Bool.false_eq_true, ↓reduceIte, ShrTokMatch.nil_iff] at htail
    subst htail
    subst r_x; subst ℓ_x
    have hval_ty : DataValHasTy hv (eraseTyData τ) := by
      cases hbor : τ.hasBorrows
      · simp only [hbor, Bool.false_eq_true, ↓reduceIte] at hp; exact hp.valHasType
      · simp only [hbor, ↓reduceIte] at hp; exact hp.1.valHasType
    have hspec : ∃ symBs : List InitSymBLeaf,
        (if τ.hasBorrows = Bool.true then
          SymTyMatchesShr τ u_pl hv ∧
            ∃ (hbor : τ.hasBorrows = Bool.true) (hsym_shr : SymTyMatchesShr τ u_pl hv) (hsz' : u_pl.sizeof = τ.sizeof),
              symBs = [⟨σ, 0, τ, hv, .shared u_pl [], [], false, hnoRefInRef, hflat, hbor,
                ⟨hnoTopRef, rfl, rfl, hsym_shr, hsz', rfl⟩⟩]
        else ShrPlainValTy τ u_pl hv ∧ u_pl.sizeof = τ.sizeof ∧ symBs = []) ∧
        symBs.flatMap InitSymBLeaf.shrArgs = [] ∧
        (∀ b ∈ symBs, (b.σ, b.τ, b.hv) ∈ ([⟨σ, τ, hv⟩] : List InitSymLeaf).map fun s => (s.σ, s.τ, s.hv)) ∧
        (valAllSymBs (Val.mkSym σ τ)).Perm (symBs.map InitSymBLeaf.σ) := by
      by_cases hbor : τ.hasBorrows = Bool.true
      · simp only [hbor, ↓reduceIte] at hp ⊢
        refine ⟨[⟨σ, 0, τ, hv, .shared u_pl [], [], false, hnoRefInRef, hflat, hbor,
            ⟨hnoTopRef, rfl, rfl, hp.1, hsz, rfl⟩⟩],
          ⟨hp.1, trivial, hp.1, hsz, rfl⟩, rfl, ?_, ?_⟩
        · intro b hb; simp only [List.mem_singleton] at hb; subst hb; simp
        · simp [Val.mkSym, hbor, valAllSymBs]
      · have hbf : τ.hasBorrows = Bool.false := Bool.eq_false_iff.mpr hbor
        simp only [hbf, Bool.false_eq_true, ↓reduceIte] at hp ⊢
        refine ⟨[], ⟨hp, hsz, rfl⟩, rfl, (by nofun), ?_⟩
        simp [Val.mkSym, hbf, valAllSymBs]
    obtain ⟨symBs, hsb_spec, hsb_rets, hsb_sub, hsb_perm⟩ := hspec
    have hsb_not_owned : ∀ b ∈ symBs, b.isOwned = Bool.true → False := fun b hb hown => by
      by_cases hbor : τ.hasBorrows = Bool.true
      · simp only [hbor, ↓reduceIte] at hsb_spec
        rcases hsb_spec with ⟨_, _, _, _, rfl⟩
        simp only [List.mem_singleton] at hb; subst hb; cases hown
      · have hbf : τ.hasBorrows = Bool.false := Bool.eq_false_iff.mpr hbor
        simp only [hbf, Bool.false_eq_true, ↓reduceIte] at hsb_spec
        rcases hsb_spec with ⟨_, _, rfl⟩; cases hb
    refine ⟨ℓ_ext, ℓ_pl, q, u_pl, symBs, hsb_spec, ?_, ?_, ?_, hsb_sub, (by nofun),
      fun r => by by_cases hr : r == ρ₀ <;> simp [hr, activeLoanMutTys, Val.mkSym] <;> split <;> rfl,
      fun r => by rw [hAe_eq r]; by_cases hr : r == ρ₀ <;> simp [hr, activeBorrowMutTys],
      fun _ => rfl, fun r w => ?_, fun r w => ?_,
      fun r => by
        have hf : symBs.filter (fun b => b.isOwned && b.τ.containsRegion r) = [] :=
          List.filter_eq_nil_iff.mpr fun b hb => by
            simp only [Bool.and_eq_true]; exact fun h => hsb_not_owned b hb h.1
        simp [hf],
      fun r => by
        rw [hAe_eq r]
        have hf : symBs.filter (fun b => b.isOwned && b.τ.containsRegion r) = [] :=
          List.filter_eq_nil_iff.mpr fun b hb => by
            simp only [Bool.and_eq_true]; exact fun h => hsb_not_owned b hb h.1
        rw [hf, List.map_nil]; split <;> rfl,
      (by nofun), fun s hs => ?_, .nil, by simp, by simp, .nil, (by nofun), (by nofun),
      by simp, ?_, ?_, fun _ => .borrowShr (.head _),
      fun fuel As ρ hlen hexp => ?_, fun fuel As hlen hexp => ?_,
      fun r => by rw [hAe_eq r]; split <;> rfl⟩
    · rw [hsb_rets, List.append_nil]; exact .refl _
    · intro e he; simp only [List.mem_singleton] at he; subst he
      refine ⟨rfl, hflat, hnoRefInRef, hsz, .head _, ?_⟩
      cases hbor : τ.hasBorrows
      · simp only [hbor, Bool.false_eq_true, ↓reduceIte] at hsb_spec ⊢; exact hsb_spec.1
      · simp only [hbor, ↓reduceIte] at hsb_spec ⊢
        obtain ⟨hs, hbor', hs', hsz', rfl⟩ := hsb_spec
        exact ⟨hs, hnoTopRef, ⟨_, .head _, rfl, rfl, rfl, rfl⟩⟩
    · intro s hs; simp only [List.mem_singleton] at hs; subst hs; exact hval_ty
    · by_cases hr : r == ρ₀
      · have h_eq : r = ρ₀ := beq_iff_eq.mp hr; subst h_eq; simp
      · have h_ne : ρ₀ ≠ r := fun heq => hr (beq_iff_eq.mpr heq.symm); simp [hr, h_ne]
    · rw [hAe_eq r]
      by_cases hr : r == ρ₀
      · have h_eq : r = ρ₀ := beq_iff_eq.mp hr; subst h_eq; simp
      · have h_ne : ρ₀ ≠ r := fun heq => hr (beq_iff_eq.mpr heq.symm); simp [hr, h_ne]
    · simp only [List.mem_singleton] at hs; subst hs
      refine .inr ⟨ρ₀, .inl ⟨.loanShr ℓ_out (Val.mkSym σ τ), by simp, ?_⟩⟩
      cases hbor : τ.hasBorrows <;> simp [Val.mkSym, hbor, Val.containsSym]
    · cases hbor : τ.hasBorrows
      · simp only [hbor, Bool.false_eq_true, ↓reduceIte] at hsb_spec
        obtain ⟨_, _, rfl⟩ := hsb_spec; simp
      · simp only [hbor, ↓reduceIte] at hsb_spec
        obtain ⟨_, _, _, _, rfl⟩ := hsb_spec; simp
    · have hf : symBs.filter InitSymBLeaf.isOwned = [] :=
        List.filter_eq_nil_iff.mpr fun b hb hown => hsb_not_owned b hb hown
      simp [hf]
    · cases fuel with
      | zero => simp at hlen
      | succ fuel' =>
        have hfs := hexp _ (.head _)
        rw [Val.expandShrLoansAux_borrowShr_of_some hfs]
        refine ⟨fun s hs => ?_, fun y hy => ?_⟩
        · simp only [List.mem_singleton] at hs; subst hs
          cases hbor : τ.hasBorrows <;> simp [Val.mkSym, hbor, bindValSymsData, DataEnv.lookup?_set]
        · have hne : y ≠ .sym σ := hy _ (.head _)
          cases hbor : τ.hasBorrows <;> simp [Val.mkSym, hbor, bindValSymsData, DataEnv.lookup?_set, hne]
    · cases fuel with
      | zero => simp at hlen
      | succ fuel' =>
        have hfs := hexp _ (.head _)
        rw [Val.expandShrLoansAux_borrowShr_of_some hfs, Val.expandShrLoansAux_mkSym]
        exact hsb_perm

private theorem InitParamBundle.of_sharedUnfold {Ω_e Ω_o : State} {ρ₀ : RegionVar} {τ : Ty} {ℓ_out : Loan}
    {v_in : Val} {A_in A_ext A_ext_in : RegionVar → List Val × List AbsProj}
    {v_llbc : LLBC.Val} {hv : DataVal}
    {shrArgs xs_sub : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val)}
    {ℓ_ext : Loan} {ℓ_pl : LLBC.Loan} {q : PosFrac} {u_pl : LLBC.Val}
    {m_in : List InitMutLeaf} {sh_in : List InitShrLeaf} {sy_in : List InitSymLeaf}
    {sb_in : List InitSymBLeaf}
    (hbor : τ.hasBorrows = Bool.true) (hunf : τ.canUnfoldShared = Bool.true)
    (_hinner : ProjOutput Ω_o τ v_in A_in)
    (hdisjLoan : v_in.containsLoan ℓ_out = Bool.false ∧ ¬ AbsMap.containsLoan A_in ℓ_out)
    (_hext_in : InitExtern Ω_e τ A_ext_in)
    (hdisj_ext : ¬ AbsMap.containsLoan A_ext_in ℓ_ext)
    (hAe_eq : ∀ r, A_ext r = ((if r == ρ₀ then [.borrowShr ℓ_ext τ] else []) ++ (A_ext_in r).1, (A_ext_in r).2))
    (hv_eq : v_llbc = .borrowShr ℓ_pl)
    (hshr_eq : shrArgs = (ρ₀, ℓ_pl, q, u_pl) :: xs_sub)
    (htm_in : TyMatchesLLBC τ u_pl hv) (hsz : u_pl.sizeof = τ.sizeof)
    (hb_in : InitParamBundle τ A_ext_in v_in A_in u_pl hv xs_sub m_in sh_in sy_in sb_in) :
    let outerLeaf : InitShrLeaf := ⟨ρ₀, ℓ_out, ℓ_ext, ℓ_pl, q, u_pl, hv, 0, τ, v_in, Bool.true, Bool.true⟩
    let shrs := outerLeaf :: sh_in.map (fun e => { e with isInParam := Bool.false })
    InitParamBundle (.ref ρ₀ τ) A_ext (.borrowShr ℓ_out τ)
      (fun r => ((if r == ρ₀ then [.loanShr ℓ_out v_in] else []) ++ (A_in r).1, (A_in r).2))
      v_llbc hv shrArgs m_in shrs sy_in sb_in := by
  intro outerLeaf shrs
  subst hv_eq hshr_eq
  obtain ⟨hso_in, hmo_in, hse_in, hme_in⟩ := hb_in.out_loan_occurs
  have hshrs_map_core : shrs.map (fun e => (e.ℓ_out, e.ℓ_pl, e.hv, e.τ)) =
      (ℓ_out, ℓ_pl, hv, τ) :: sh_in.map (fun e => (e.ℓ_out, e.ℓ_pl, e.hv, e.τ)) := by
    simp [shrs, outerLeaf, List.map_map, Function.comp_def]
  have hsub_core : ∀ x ∈ sh_in.map (fun e => (e.ℓ_out, e.ℓ_pl, e.hv, e.τ)),
      x ∈ shrs.map (fun e => (e.ℓ_out, e.ℓ_pl, e.hv, e.τ)) := fun x hx => by
    rw [hshrs_map_core]; exact List.mem_cons_of_mem _ hx
  have huv_in : UnfoldedValMatch sy_in sh_in τ v_in u_pl hv := hb_in.unfolded_val hunf
  have huv_props := huv_in.valProps
  have hnot_out : ℓ_out ∉ sh_in.map InitShrLeaf.ℓ_out := fun hm => by
    obtain ⟨e, he, heq⟩ := List.mem_map.mp hm
    exact hdisjLoan.2 (heq ▸ hso_in e he)
  have hnot_ext : ℓ_ext ∉ sh_in.map InitShrLeaf.ℓ_ext := fun hm => by
    obtain ⟨e, he, heq⟩ := List.mem_map.mp hm
    exact hdisj_ext (heq ▸ hse_in e he)
  have hsh_in_out_nd : ((sh_in.map fun e => { e with isInParam := Bool.false }).map InitShrLeaf.ℓ_out).Nodup := by
    rw [List.map_map]; exact hb_in.shrs_out_nodup
  have hsh_in_ext_nd : ((sh_in.map fun e => { e with isInParam := Bool.false }).map InitShrLeaf.ℓ_ext).Nodup := by
    rw [List.map_map]; exact hb_in.shrs_ext_nodup
  have hm_nil : m_in = [] := by
    cases hm : m_in with
    | nil => rfl
    | cons m ms =>
      have hmem : m ∈ m_in := hm ▸ .head _
      have hll := hb_in.mut_llbc m.ρ
      rw [llbcLoansAt_eq_nil_of_canUnfoldShared m.ρ u_pl hunf] at hll
      have hmem_map : (m.ℓ_pl, m.τ) ∈ (m_in.filter (fun m' => m'.ρ == m.ρ)).map (fun m' => (m'.ℓ_pl, m'.τ)) :=
        List.mem_map_of_mem (List.mem_filter.mpr ⟨hmem, beq_self_eq_true _⟩)
      rw [← hll] at hmem_map
      nomatch hmem_map
  refine ⟨?_, ?_, hb_in.sym_ty, hb_in.symB_sub_syms, hb_in.mut_noBor,
    fun r => ?_, fun r => ?_, fun _ => by subst hm_nil; rfl, fun r w => ?_, fun r w => ?_,
    fun r => hb_in.out_projs_eq r,
    fun r => by rw [hAe_eq r]; exact hb_in.ext_projs_eq r,
    by nofun, fun s hs => ?_, hb_in.muts_out_nodup, ?_, ?_, hb_in.muts_ext_nodup,
    ?_, ?_, hb_in.syms_nodup, hb_in.symBs_nodup, hb_in.symBs_ext_nodup,
    fun _ => .borrowShr (.head _),
    fun fuel As ρ hlen hexp => ?_, fun fuel As hlen hexp => ?_, fun r => ?_⟩
  · simp only [shrs, outerLeaf, List.map_cons, List.map_map, Function.comp_def, List.cons_append]
    exact .cons _ hb_in.shrArgs_perm
  · intro e he
    rcases List.mem_cons.mp he with rfl | he_in
    · refine ⟨hbor, hunf, htm_in, hsz, UnfoldedValMatch.mono (fun _ h => h) hsub_core huv_in⟩
    · obtain ⟨e₀, he₀, rfl⟩ := List.mem_map.mp he_in
      have hm₀ := hb_in.shr_match e₀ he₀
      cases hu : e₀.isUnfolded <;> simp only [hu, Bool.false_eq_true, ↓reduceIte] at hm₀ ⊢
      · exact hm₀
      · obtain ⟨h1, h2, h3, h4, h5⟩ := hm₀
        exact ⟨h1, h2, h3, h4, UnfoldedValMatch.mono (fun _ h => h) hsub_core h5⟩
  · simp only [List.flatMap_append]
    by_cases hr : r == ρ₀
    · simp [hr, activeLoanMutTys, huv_props.2.2.2.2.2.2, hb_in.mut_out r]
    · simp [hr, hb_in.mut_out r]
  · rw [hAe_eq r]
    by_cases hr : r == ρ₀ <;> simp [hr, activeBorrowMutTys, hb_in.mut_ext r]
  · rw [List.mem_append, hb_in.out_mem r w]
    simp only [shrs, List.mem_cons, List.mem_map]
    constructor
    · rintro (hm | (⟨e, he, hr, hw⟩ | ⟨m, hm, hr, hw⟩))
      · by_cases hr : r == ρ₀
        · simp only [hr, ↓reduceIte, List.mem_singleton] at hm
          exact .inl ⟨outerLeaf, .inl rfl, (beq_iff_eq.mp hr).symm, hm⟩
        · simp [hr] at hm
      · exact .inl ⟨{ e with isInParam := Bool.false }, .inr ⟨e, he, rfl⟩, hr, hw⟩
      · exact .inr ⟨m, hm, hr, hw⟩
    · rintro (⟨e, rfl | ⟨e₀, he₀, rfl⟩, hr, hw⟩ | ⟨m, hm, hr, hw⟩)
      · exact .inl (by simp [outerLeaf, ← hr, hw])
      · exact .inr (.inl ⟨e₀, he₀, hr, hw⟩)
      · exact .inr (.inr ⟨m, hm, hr, hw⟩)
  · rw [hAe_eq r, List.mem_append, hb_in.ext_mem r w]
    simp only [shrs, List.mem_cons, List.mem_map]
    constructor
    · rintro (hm | (⟨e, he, hr, hw⟩ | ⟨m, hm, hr, hw⟩))
      · by_cases hr : r == ρ₀
        · simp only [hr, ↓reduceIte, List.mem_singleton] at hm
          exact .inl ⟨outerLeaf, .inl rfl, (beq_iff_eq.mp hr).symm, hm⟩
        · simp [hr] at hm
      · exact .inl ⟨{ e with isInParam := Bool.false }, .inr ⟨e, he, rfl⟩, hr, hw⟩
      · exact .inr ⟨m, hm, hr, hw⟩
    · rintro (⟨e, rfl | ⟨e₀, he₀, rfl⟩, hr, hw⟩ | ⟨m, hm, hr, hw⟩)
      · exact .inl (by simp [outerLeaf, ← hr, hw])
      · exact .inr (.inl ⟨e₀, he₀, hr, hw⟩)
      · exact .inr (.inr ⟨m, hm, hr, hw⟩)
  · rcases hb_in.sym_occurs s hs with hcv | ⟨r, hr⟩
    · refine .inr ⟨ρ₀, .inl ⟨.loanShr ℓ_out v_in, by simp, ?_⟩⟩
      simp [Val.containsSym, hcv]
    · refine .inr ⟨r, hr.elim
        (fun ⟨w, hw, hc⟩ => .inl ⟨w, List.mem_append_right _ hw, hc⟩)
        (fun ⟨p, hp, hc⟩ => .inr ⟨p, hp, hc⟩)⟩
  · rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, hsh_in_out_nd⟩
    rw [List.map_map]; exact hnot_out
  · rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, hsh_in_ext_nd⟩
    rw [List.map_map]; exact hnot_ext
  · intro m hm e he heq
    rcases List.mem_cons.mp he with rfl | he_in
    · have hcon := hmo_in m hm; rw [heq] at hcon; exact hdisjLoan.2 hcon
    · obtain ⟨e₀, he₀, rfl⟩ := List.mem_map.mp he_in
      exact hb_in.out_mut_shr_disj m hm e₀ he₀ heq
  · intro m hm e he heq
    rcases List.mem_cons.mp he with rfl | he_in
    · have hcon := hme_in m hm; rw [heq] at hcon; exact hdisj_ext hcon
    · obtain ⟨e₀, he₀, rfl⟩ := List.mem_map.mp he_in
      exact hb_in.ext_mut_shr_disj m hm e₀ he₀ heq
  · simp only [shrs, List.length_cons, List.length_map] at hlen
    cases fuel with
    | zero => simp at hlen
    | succ fuel' =>
      have hfs := hexp outerLeaf (.head _)
      rw [Val.expandShrLoansAux_borrowShr_of_some hfs]
      exact hb_in.bind_syms_aux fuel' As ρ (by omega) fun e he =>
        hexp { e with isInParam := Bool.false } (List.mem_cons_of_mem _ (List.mem_map_of_mem he))
  · simp only [shrs, List.length_cons, List.length_map] at hlen
    cases fuel with
    | zero => simp at hlen
    | succ fuel' =>
      have hfs := hexp outerLeaf (.head _)
      rw [Val.expandShrLoansAux_borrowShr_of_some hfs]
      exact hb_in.valAllSymBs_perm_aux fuel' As (by omega) fun e he =>
        hexp { e with isInParam := Bool.false } (List.mem_cons_of_mem _ (List.mem_map_of_mem he))
  · rw [hAe_eq r, hb_in.projBorrows_len r, llbcMutProjSlotsAt_eq_nil_of_canUnfoldShared r u_pl hunf]
    rfl

private theorem llbcShrLeaves_containsRegion {τ : Ty} {v_llbc : LLBC.Val} {hv : DataVal} :
    ∀ x ∈ llbcShrLeaves τ v_llbc hv,
      τ.containsRegion x.1 = Bool.true ∧
      (∀ r', x.2.2.1.containsRegion r' = Bool.true → τ.containsRegion r' = Bool.true) := by
  induction τ generalizing v_llbc hv with
  | pair τ₀ τ₁ ih₀ ih₁ =>
    intro x hx; cases v_llbc <;> cases hv <;> simp only [llbcShrLeaves, List.mem_append, List.not_mem_nil] at hx
    · exact hx.elim
        (fun h => let h0 := ih₀ x h; ⟨by simp [Ty.containsRegion, h0.1], fun r' hr' => by simp [Ty.containsRegion, h0.2 r' hr']⟩)
        (fun h => let h1 := ih₁ x h; ⟨by simp [Ty.containsRegion, h1.1], fun r' hr' => by simp [Ty.containsRegion, h1.2 r' hr']⟩)
  | sum τ₀ τ₁ ih₀ ih₁ =>
    intro x hx; cases v_llbc <;> cases hv <;> simp only [llbcShrLeaves, List.not_mem_nil] at hx
    · let h0 := ih₀ x hx
      exact ⟨by simp [Ty.containsRegion, h0.1], fun r' hr' => by simp [Ty.containsRegion, h0.2 r' hr']⟩
    · let h1 := ih₁ x hx
      exact ⟨by simp [Ty.containsRegion, h1.1], fun r' hr' => by simp [Ty.containsRegion, h1.2 r' hr']⟩
  | ref ρ₀ τ₀ =>
    intro x hx; cases v_llbc <;> simp only [llbcShrLeaves, List.mem_singleton, List.not_mem_nil] at hx
    subst hx; exact ⟨by simp [Ty.containsRegion], fun r' hr' => by simp [Ty.containsRegion, hr']⟩
  | refMut ρ₀ τ₀ ih =>
    intro x hx; cases v_llbc <;> simp only [llbcShrLeaves] at hx
    all_goals first
      | cases hx
      | (split at hx
         · let hi := ih x hx
           exact ⟨by simp [Ty.containsRegion, hi.1], fun r' hr' => by simp [Ty.containsRegion, hi.2 r' hr']⟩
         · cases hx)
  | bool | int | unit | rawPtr _ | unsafeCell _ | adt _ =>
    intro x hx; cases v_llbc <;> cases hv <;> simp [llbcShrLeaves] at hx

private theorem shrTokAt_eq_nil_of_containsRegion_false {r : RegionVar} {τ : Ty} {v_llbc : LLBC.Val} {hv : DataVal}
    {shrArgs : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val)}
    (hsm : ShrTokMatch shrArgs (llbcShrLeaves τ v_llbc hv))
    (hcf : τ.containsRegion r = Bool.false) :
    shrTokAt r shrArgs = [] := by
  rw [shrTokAt, List.map_eq_nil_iff, List.filter_eq_nil_iff]
  intro x hx heq
  have h1 : x.1 = r := beq_iff_eq.mp heq
  have hall : ∀ y ∈ shrArgs, τ.containsRegion y.1 = Bool.true := by
    have hys : ∀ l ∈ llbcShrLeaves τ v_llbc hv,
        τ.containsRegion l.1 = Bool.true ∧
        (∀ r', l.2.2.1.containsRegion r' = Bool.true → τ.containsRegion r' = Bool.true) :=
      llbcShrLeaves_containsRegion
    clear heq h1 hx
    suffices hgen : ∀ (n : Nat) (xs : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val))
        (leaves : List (RegionVar × LLBC.Loan × Ty × DataVal)),
        xs.length ≤ n →
        ShrTokMatch xs leaves →
        (∀ l ∈ leaves, τ.containsRegion l.1 = Bool.true ∧
          (∀ r', l.2.2.1.containsRegion r' = Bool.true → τ.containsRegion r' = Bool.true)) →
        ∀ y ∈ xs, τ.containsRegion y.1 = Bool.true from
      hgen shrArgs.length shrArgs (llbcShrLeaves τ v_llbc hv) (Nat.le_refl _) hsm hys
    intro n
    refine Nat.strongRecOn n (fun n ih_n => ?_)
    intro xs leaves hlen hsm hys y hy
    cases leaves with
    | nil => rw [ShrTokMatch.nil_iff] at hsm; subst hsm; cases hy
    | cons l leaves' =>
      rcases l with ⟨r_l, ℓ_leaf, τ', hv'⟩
      cases xs with
      | nil => cases hy
      | cons x rest =>
        rcases x with ⟨r_x, ℓ_pl, q, u_pl⟩
        rw [ShrTokMatch_cons_cons] at hsm
        rcases hsm with ⟨rfl, _, _, _, htail⟩
        rcases List.mem_cons.mp hy with rfl | hy'
        · exact (hys _ (.head _)).1
        · have htl := fun l' hl' => hys l' (.tail _ hl')
          cases hhr : τ'.hasRef
          · simp only [hhr, Bool.false_eq_true, ↓reduceIte] at htail
            exact ih_n rest.length (by simp at hlen; omega) rest leaves' (Nat.le_refl _) htail htl y hy'
          · simp only [hhr, ↓reduceIte] at htail
            cases hsp : splitCallShrFor τ' u_pl rest with
            | none => rw [hsp] at htail; cases htail
            | some p =>
              rcases p with ⟨xs_sub, xs_after⟩
              rw [hsp] at htail; dsimp only at htail
              have happ := splitShrListFor_eq_some_append _ hsp
              have hmem : y ∈ xs_sub ∨ y ∈ xs_after := by
                rw [← List.mem_append, happ.1]; exact hy'
              rcases hmem with hy_sub | hy_after
              · have hsub_hys : ∀ l' ∈ llbcShrLeaves τ' u_pl hv',
                    τ.containsRegion l'.1 = Bool.true ∧
                    (∀ r', l'.2.2.1.containsRegion r' = Bool.true → τ.containsRegion r' = Bool.true) := by
                  intro l' hl'
                  have hsub' := llbcShrLeaves_containsRegion l' hl'
                  have hpar := (hys _ (.head _)).2
                  exact ⟨hpar _ hsub'.1, fun r' hr' => hpar _ (hsub'.2 r' hr')⟩
                have hlt : xs_sub.length < n := by
                  have hle : xs_sub.length ≤ rest.length := by rw [← happ.1]; simp
                  simp at hlen; omega
                exact ih_n xs_sub.length hlt xs_sub (llbcShrLeaves τ' u_pl hv') (Nat.le_refl _)
                  htail.1 hsub_hys y hy_sub
              · exact ih_n xs_after.length (by simp at hlen; have := happ.2; omega)
                  xs_after leaves' (Nat.le_refl _) htail.2 htl y hy_after
  rw [← h1, hall x hx] at hcf; cases hcf

private theorem InitParamBundle.of_symProj {Ω_e : State} {τ : Ty} {σ : SymId}
    (hbor : τ.hasBorrows = Bool.true) (hflat : τ.flatMut = Bool.true)
    (hhead : τ.isSymProjHead = Bool.true) (hnoRefInRef : τ.noRefInRef = Bool.true)
    {A_ext : RegionVar → List Val × List AbsProj} {v_llbc : LLBC.Val} {hv : DataVal}
    {shrArgs : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val)}
    (hext : InitExtern Ω_e τ A_ext) (htm : TyMatchesLLBC τ v_llbc hv)
    (hsm : ShrTokMatch shrArgs (llbcShrLeaves τ v_llbc hv)) :
    ∃ σ_ext,
      let shrOrig := shrArgs.map fun x => (x.2.1, x.2.2.1, x.2.2.2)
      InitParamBundle τ A_ext (.symB σ τ)
        (fun r => ([], if τ.containsRegion r then [.projLoans σ τ [r]] else []))
        v_llbc hv shrArgs [] [] [⟨σ, τ, hv⟩]
        [⟨σ, σ_ext, τ, hv, .owned v_llbc shrOrig, shrArgs, true, hnoRefInRef, hflat, hbor,
          ⟨htm.to_symTyMatchesOwn_of_shrTokMatch hflat hsm, hsm.to_symShrTokMatch hflat, hsm, rfl, rfl⟩⟩] := by
  obtain ⟨σ_ext, _, _, _, hAe_eq⟩ := InitExtern.inv_symProj hbor hhead hext
  have hsym := htm.to_symTyMatchesOwn_of_shrTokMatch hflat hsm
  refine ⟨σ_ext, by simp, (by nofun), ?_, ?_, (by nofun), fun _ => rfl,
    fun r => by rw [hAe_eq]; dsimp only; split <;> rfl,
    fun _ => llbcLoansAt_eq_nil_of_isSymProjHead v_llbc hhead,
    fun _ _ => by simp, fun r _ => by rw [hAe_eq]; dsimp only; split <;> simp,
    fun r => by cases hcr : τ.containsRegion r <;> simp [hcr],
    fun r => by rw [hAe_eq]; cases hcr : τ.containsRegion r <;> simp [hcr],
    fun σ' τ' h => ?_, fun s hs => ?_, .nil, .nil, .nil, .nil, (by nofun), (by nofun),
    by simp, by simp, by simp,
    fun hunf => by cases τ <;> (try simp [Ty.isSymProjHead] at hhead) <;> simp [Ty.canUnfoldShared] at hunf,
    fun fuel As ρ _ _ => ?_, fun fuel As _ _ => by simp [valAllSymBs],
    fun r => ?_⟩
  · intro s hs; simp only [List.mem_singleton] at hs; subst hs; exact hsym.valHasType
  · intro b hb; simp only [List.mem_singleton] at hb; subst hb; simp
  · simp only [valAllSymTys, List.mem_singleton] at h; cases h; exact ⟨_, .head _, rfl, rfl⟩
  · simp only [List.mem_singleton] at hs; subst hs; exact .inl (by simp [Val.containsSym])
  · refine ⟨fun s hs => ?_, fun y hy => ?_⟩
    · simp only [List.mem_singleton] at hs; subst hs
      simp [bindValSymsData, DataEnv.lookup?_set]
    · have hne : y ≠ .sym σ := hy _ (.head _)
      simp [bindValSymsData, DataEnv.lookup?_set, hne]
  · rw [hAe_eq]
    by_cases hcr : τ.containsRegion r = Bool.true
    · cases τ with
      | adt s =>
        have hsb : s.hasBorrows = Bool.true := hbor
        simp only [hcr, ↓reduceIte, AbsProj.projBorrowsSlotData?, llbcMutProjSlotsAt, hsb, Bool.true_and,
          List.filterMap_cons, List.filterMap_nil]
        cases giveBackDataTy? [r] (.adt s) <;> rfl
      | sum τ₀ τ₁ =>
        have hsb : (τ₀.sum τ₁).hasBorrows = Bool.true := hbor
        simp only [hcr, ↓reduceIte, AbsProj.projBorrowsSlotData?, llbcMutProjSlotsAt, hsb, Bool.true_and,
          List.filterMap_cons, List.filterMap_nil]
        cases giveBackDataTy? [r] (.sum τ₀ τ₁) <;> rfl
      | _ => simp [Ty.isSymProjHead] at hhead
    · have hcf : τ.containsRegion r = Bool.false := Bool.eq_false_iff.mpr hcr
      simp only [hcf, Bool.false_eq_true, ↓reduceIte, List.filterMap_nil, List.length_nil]
      rw [llbcMutProjSlotsAt_eq_nil_of_containsRegion_false hcf]; rfl

theorem InitParamBundle.exists_of_projOutput {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {γt : LLBC.ThreadId} {Ω_e Ω_o : State} {τ : Ty}
    {A_ext A_out : RegionVar → List Val × List AbsProj} {v_param : Val} {v_llbc : LLBC.Val} {hv : DataVal}
    {shrArgs : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val)}
    (hext : InitExtern Ω_e τ A_ext) (hout : ProjOutput Ω_o τ v_param A_out)
    (htm : TyMatchesLLBC τ v_llbc hv)
    (hsm : ShrTokMatch shrArgs (llbcShrLeaves τ v_llbc hv)) :
    ∃ (muts : List InitMutLeaf) (shrs : List InitShrLeaf) (syms : List InitSymLeaf)
        (symBs : List InitSymBLeaf),
      InitParamBundle τ A_ext v_param A_out v_llbc hv shrArgs muts shrs syms symBs ∧
      (∀ r (S_sym' : SymCtx), (∀ b ∈ symBs, b.isOwned = Bool.true → S_sym' b.σ_ext = some b.real) →
        ∀ hvs, hvs.length = (llbcMutProjSlotsAt r τ v_llbc).length →
          absProjMutOutputs (GF := GF) γt S_sym' (A_ext r).2 hvs ⊢
            concreteProjMut γt r (llbcMutProjSlotsAt r τ v_llbc) hvs) ∧
      (∀ r (S_sym' : SymCtx), (∀ b ∈ symBs, b.isOwned = Bool.true → S_sym' b.σ_ext = some b.real) →
        absProjShrOutputs (GF := GF) γt S_sym' (A_ext r).2 ⊢
          rawShrTokBag γt (shrTokAt r (symBs.flatMap InitSymBLeaf.shrArgs)) ∗
            concreteProjShr γt r (adtShrSlotsAt r τ v_llbc)) ∧
      (∀ (L : Loan → LLBC.Loan) (S : ShrCtx) (S_sym' : SymCtx) (ρ : DataEnv),
        (∀ m ∈ muts, L m.ℓ_out = m.ℓ_pl) →
        (∀ e ∈ shrs, L e.ℓ_out = e.ℓ_pl ∧ S e.ℓ_out = some (e.u_pl, e.hv)) →
        (∀ s ∈ syms, ρ.lookup? (.sym s.σ) = some s.hv) →
        (∀ b ∈ symBs, S_sym' b.σ = some b.real) →
        rawShrTokBag (GF := GF) γt (shrArgs.map fun x => (x.2.1, x.2.2.1.toShrFrac, x.2.2.2)) ⊢
          OwnValLoanFrac γt L S ρ (shrParamFracFold shrs) FracMap.empty v_param v_llbc hv S_sym' ∗
          ([∗list] e ∈ shrs, optShrTok γt L S e.ℓ_out
            (some (if e.isInParam then e.q.half else e.q).toShrFrac)) ∗
          symRawShrBagOf γt S_sym' (valAllSymBs v_param)) := by
  induction hout generalizing A_ext v_llbc hv shrArgs with
  | @symbolic τ₀ σ hnb _ =>
    have hb := InitParamBundle.of_symbolic (σ := σ) hnb hext htm hsm
    have hp := htm.inv_plain hnb
    have hae := InitExtern.inv_empty_of_hasBorrows_false hnb hext
    refine ⟨[], [], [⟨σ, τ₀, hv⟩], [], hb,
      fun r S_sym' _ hvs hlen => ?_,
      fun r S_sym' _ => ?_,
      fun L S S_sym' ρ _ _ hρ _ => ?_⟩
    · rw [llbcMutProjSlotsAt_eq_nil_of_hasProjTy_false _ (Ty.hasProjTy_eq_false_of_hasBorrows_false hnb)] at hlen ⊢
      rw [hae r]
      cases hvs with | nil => dsimp only [absProjMutOutputs, concreteProjMut]; iintro _; ipureintro; trivial | cons _ _ => simp at hlen
    · rw [hae r, adtShrSlotsAt_eq_nil_of_hasProjTy_false _ (Ty.hasProjTy_eq_false_of_hasBorrows_false hnb)]
      simp only [List.flatMap_nil, shrTokAt, List.filter_nil, List.map_nil]
      dsimp only [absProjShrOutputs, rawShrTokBag, concreteProjShr]
      iintro _; isplitl [] <;> (ipureintro; trivial)
    · iintro _
      isplitl []
      · dsimp only [OwnValLoanFrac, shrParamFracFold, List.foldr_nil]
        ipureintro; exact ⟨hρ _ (.head _), hp, hp.sizeof_eq, rfl, rfl⟩
      · isplitl []
        · iapply BI.BigSepL.bigSepL_nil.mpr; ipureintro; trivial
        · dsimp only [valAllSymBs, symRawShrBagOf]; ipureintro; trivial
  | @«mut» ρ₀ τ₀ σ ℓ_out hnb _ _ =>
    obtain ⟨ℓ_ext, ℓ_pl, _, hb⟩ := InitParamBundle.of_mut (σ := σ) (ℓ_out := ℓ_out) hnb hext htm hsm
    obtain ⟨ℓ_pl', v_in', heq_v, hp⟩ := htm.inv_mut_plain hnb
    have hmut_eq : ℓ_pl' = ℓ_pl := by
      have := hb.mut_llbc ρ₀
      rw [heq_v] at this; simp [llbcLoansAt] at this; exact this
    subst heq_v hmut_eq
    obtain ⟨_, _, _, hAe_eq⟩ := InitExtern.inv_mut hext
    refine ⟨[⟨ρ₀, ℓ_out, ℓ_ext, ℓ_pl', τ₀⟩], [], [⟨σ, τ₀, hv⟩], [], hb,
      fun r S_sym' _ hvs hlen => ?_,
      fun r S_sym' _ => ?_,
      fun L S S_sym' ρ hL _ hρ _ => ?_⟩
    · rw [hAe_eq r]
      dsimp only [llbcMutProjSlotsAt] at hlen ⊢
      cases hvs with
      | nil => by_cases hr : r == ρ₀ <;> simp [hr, absProjMutOutputs, concreteProjMut] <;> (iintro _; ipureintro; trivial)
      | cons _ _ => simp at hlen
    · rw [hAe_eq r]
      simp only [List.flatMap_nil, shrTokAt, List.filter_nil, List.map_nil, adtShrSlotsAt]
      dsimp only [rawShrTokBag, concreteProjShr]
      iintro _; isplitl [] <;> (ipureintro; trivial)
    · iintro _
      isplitl []
      · dsimp only [OwnValLoanFrac, shrParamFracFold, List.foldr_nil]
        iexists v_in'
        isplitl []; · ipureintro; rw [hL _ (.head _)]
        · ipureintro; exact ⟨hρ _ (.head _), hp, hp.sizeof_eq, rfl, rfl⟩
      · isplitl []
        · iapply BI.BigSepL.bigSepL_nil.mpr; ipureintro; trivial
        · dsimp only [valAllSymBs, symRawShrBagOf]; ipureintro; trivial
  | @shared ρ₀ τ₀ σ ℓ_out hflat _ _ hnoRefInRef hnoTopRef =>
    obtain ⟨ℓ_ext, ℓ_pl, q, u_pl, symBs, hspec, hb⟩ :=
      InitParamBundle.of_shared_aux (σ := σ) (ℓ_out := ℓ_out) hflat hnoRefInRef hnoTopRef hext htm hsm
    obtain ⟨ℓ_pl', rfl, _⟩ := htm.inv_shr_ref
    have hllbc_eq : ℓ_pl' = ℓ_pl := by
      have hperm := hb.shrArgs_perm
      have hsr : symBs.flatMap InitSymBLeaf.shrArgs = [] := by
        cases hbor : τ₀.hasBorrows
        · simp only [hbor, Bool.false_eq_true, ↓reduceIte] at hspec; obtain ⟨_, _, rfl⟩ := hspec; rfl
        · simp only [hbor, ↓reduceIte] at hspec; obtain ⟨_, _, _, _, rfl⟩ := hspec; rfl
      rw [hsr, List.append_nil] at hperm
      have hnr := hasRef_eq_false_of_hasTopRef_false_of_flatMut hnoTopRef hflat
      dsimp only [llbcShrLeaves] at hsm
      have hmem : (ρ₀, ℓ_pl, q, u_pl) ∈ shrArgs := hperm.symm.mem_iff.mp (.head _)
      cases shrArgs with
      | nil => simp at hsm
      | cons x rest =>
        rw [ShrTokMatch_cons_cons] at hsm
        rcases hsm with ⟨_, hℓ_eq, _, _, htail⟩
        simp only [hnr, Bool.false_eq_true, ↓reduceIte, ShrTokMatch.nil_iff] at htail
        subst htail
        rw [List.mem_singleton] at hmem; cases hmem; exact hℓ_eq.symm
    subst hllbc_eq
    obtain ⟨_, _, hAe_eq⟩ := InitExtern.inv_shared hnoTopRef hext
    refine ⟨[], [⟨ρ₀, ℓ_out, ℓ_ext, ℓ_pl', q, u_pl, hv, σ, τ₀, Val.mkSym σ τ₀, Bool.true, Bool.false⟩],
      [⟨σ, τ₀, hv⟩], symBs, hb,
      fun r S_sym' _ hvs hlen => ?_,
      fun r S_sym' _ => ?_,
      fun L S S_sym' ρ _ hLS _ _ => ?_⟩
    · rw [hAe_eq r]
      dsimp only [llbcMutProjSlotsAt] at hlen ⊢
      cases hvs with
      | nil => by_cases hr : r == ρ₀ <;> simp [hr, absProjMutOutputs, concreteProjMut] <;> (iintro _; ipureintro; trivial)
      | cons _ _ => simp at hlen
    · have hsr : symBs.flatMap InitSymBLeaf.shrArgs = [] := by
        cases hbor : τ₀.hasBorrows
        · simp only [hbor, Bool.false_eq_true, ↓reduceIte] at hspec; obtain ⟨_, _, rfl⟩ := hspec; rfl
        · simp only [hbor, ↓reduceIte] at hspec; obtain ⟨_, _, _, _, rfl⟩ := hspec; rfl
      rw [hsr, hAe_eq r]
      simp only [shrTokAt, List.filter_nil, List.map_nil, adtShrSlotsAt]
      dsimp only [rawShrTokBag, concreteProjShr]
      iintro _; isplitl [] <;> (ipureintro; trivial)
    · obtain ⟨hL, hS⟩ := hLS _ (.head _)
      have hargs : shrArgs = [(ρ₀, ℓ_pl', q, u_pl)] := by
        have hperm := hb.shrArgs_perm
        have hsr : symBs.flatMap InitSymBLeaf.shrArgs = [] := by
          cases hbor : τ₀.hasBorrows
          · simp only [hbor, Bool.false_eq_true, ↓reduceIte] at hspec; obtain ⟨_, _, rfl⟩ := hspec; rfl
          · simp only [hbor, ↓reduceIte] at hspec; obtain ⟨_, _, _, _, rfl⟩ := hspec; rfl
        rw [hsr, List.append_nil] at hperm
        exact hperm.length_eq |> fun hl => by
          cases shrArgs with
          | nil => simp at hl
          | cons a t => cases t with
            | cons _ _ => simp at hl
            | nil =>
              have hmem : a ∈ [(ρ₀, ℓ_pl', q, u_pl)] := hperm.mem_iff.mp (.head _)
              simp only [List.mem_singleton] at hmem; subst hmem; rfl
      rw [hargs]; dsimp only [List.map, rawShrTokBag, rawShrTok]
      iintro ⟨⟨%a_pl, Hshr, #Haddr⟩, _⟩
      icases (shrLoanTokFrac_half (GF := GF) (γt := γt) (ℓ := ℓ_pl') (f := q.toShrFrac) (v := u_pl)).mp $$ Hshr
        with ⟨H₁, H₂⟩
      isplitl [H₁]
      · dsimp only [OwnValLoanFrac, shrParamFracFold, List.foldr_cons, List.foldr_nil]
        simp only [↓reduceIte]
        rw [FracMap.add_empty]; iexists q.half, a_pl, u_pl, hv
        isplitl []; · ipureintro; exact ⟨by rw [hL], hS, rfl, rfl, trivial⟩
        · rw [hL, PosFrac.half_toShrFrac]; iframe H₁ Haddr
      · isplitl [H₂]
        · iapply (BI.BigSepL.bigSepL_singleton (PROP := IProp GF)).mpr
          dsimp only [optShrTok]; simp only [↓reduceIte]
          iexists a_pl, u_pl, hv; isplitl []; · ipureintro; exact hS
          · rw [hL, PosFrac.half_toShrFrac]; iframe H₂ Haddr
        · dsimp only [valAllSymBs, symRawShrBagOf]; ipureintro; trivial
  | @sharedUnfold ρ₀ τ₀ ℓ_out v_in A_in hbor hunf hfl_out hinner hdisjLoan ih =>
    obtain ⟨ℓ_ext, A_ext_in, hext_in, _, hdisj_ext, hAe_eq⟩ := InitExtern.inv_sharedUnfold hbor hunf hext
    obtain ⟨ℓ_pl', rfl, _⟩ := htm.inv_shr_ref
    have htr : τ₀.hasTopRef = Bool.true := (Ty.canUnfoldShared_hasBorrows_eq_hasTopRef hunf).symm.trans hbor
    have hhr : τ₀.hasRef = Bool.true := Ty.hasRef_of_hasTopRef htr
    dsimp only [llbcShrLeaves] at hsm
    cases shrArgs with
    | nil => simp at hsm
    | cons x rest =>
      rcases x with ⟨r_x, ℓ_x, q, u_pl⟩
      rw [ShrTokMatch_cons_cons] at hsm
      rcases hsm with ⟨hr_eq, hℓ_eq, hp, hsz, hsm_tail⟩
      subst r_x ℓ_x
      simp only [hbor, hhr, ↓reduceIte] at hp hsm_tail
      cases hsp : splitCallShrFor τ₀ u_pl rest with
      | none => rw [hsp] at hsm_tail; cases hsm_tail
      | some p =>
        rcases p with ⟨xs_sub, xs_after⟩
        rw [hsp] at hsm_tail; dsimp only at hsm_tail
        obtain ⟨hsm_in, hsm_after⟩ := hsm_tail
        rw [ShrTokMatch.nil_iff] at hsm_after; subst hsm_after
        have hrest_eq : rest = xs_sub := by
          have happ := (splitShrListFor_eq_some_append _ hsp).1
          simpa using happ.symm
        subst hrest_eq
        have htm_in : TyMatchesLLBC τ₀ u_pl hv := hp.1.to_tyMatchesLLBC_of_canUnfoldShared hunf
        obtain ⟨m_in, sh_in, sy_in, sb_in, hb_in, hpm_in, hps_in, halloc_in⟩ :=
          ih hext_in htm_in hsm_in
        let outerLeaf : InitShrLeaf :=
          ⟨ρ₀, ℓ_out, ℓ_ext, ℓ_pl', q, u_pl, hv, 0, τ₀, v_in, Bool.true, Bool.true⟩
        let shrs := outerLeaf :: sh_in.map (fun e => { e with isInParam := Bool.false })
        have hb_out := InitParamBundle.of_sharedUnfold (v_llbc := .borrowShr ℓ_pl')
          (shrArgs := (ρ₀, ℓ_pl', q, u_pl) :: rest) (ℓ_pl := ℓ_pl') (q := q)
          hbor hunf hinner hdisjLoan hext_in hdisj_ext hAe_eq rfl rfl htm_in hsz hb_in
        refine ⟨m_in, shrs, sy_in, sb_in, hb_out,
          fun r S_sym' hSb hvs hlen => ?_,
          fun r S_sym' hSb => ?_,
          fun L S S_sym' ρ hL hLS hρ hSb => ?_⟩
        · rw [hAe_eq r]
          dsimp only [llbcMutProjSlotsAt] at hlen ⊢
          have hpm_r := hpm_in r S_sym' hSb hvs
          rw [llbcMutProjSlotsAt_eq_nil_of_canUnfoldShared r u_pl hunf] at hpm_r
          exact hpm_r hlen
        · rw [hAe_eq r]
          simpa only [adtShrSlotsAt, adtShrSlotsAt_eq_nil_of_canUnfoldShared r u_pl hunf] using
            hps_in r S_sym' hSb
        · dsimp only [List.map, rawShrTokBag, rawShrTok]
          iintro ⟨⟨%a_pl, Hshr, #Haddr⟩, Hraw_in⟩
          icases (shrLoanTokFrac_half (GF := GF) (γt := γt) (ℓ := ℓ_pl') (f := q.toShrFrac) (v := u_pl)).mp $$ Hshr
            with ⟨H₁, H₂⟩
          have hLS_in : ∀ e ∈ sh_in, L e.ℓ_out = e.ℓ_pl ∧ S e.ℓ_out = some (e.u_pl, e.hv) :=
            fun e he => hLS { e with isInParam := Bool.false }
              (List.mem_cons_of_mem _ (List.mem_map_of_mem he))
          icases halloc_in L S S_sym' ρ hL hLS_in hρ hSb $$ Hraw_in with ⟨Hv_in, Htoks_in, _⟩
          have huv_in := hb_in.unfolded_val hunf
          ihave Hbag_param :=
            (ownValLoanFrac_to_shrTokBag_of_unfolded (GF := GF) (γt := γt) (L := L) (S := S)
              hb_in.shrs_out_nodup huv_in) $$ Hv_in
          ihave Hbag_pool :=
            (list_optShrTok_iff_shrTokBag (GF := GF) (γt := γt) (L := L) (S := S)
              (fun e => (if e.isInParam then e.q.half else e.q).toShrFrac) hb_in.shrs_out_nodup).mp $$ Htoks_in
          ihave Hbag_full : shrTokBag (GF := GF) γt L S
              (sh_in.foldr (fun e acc => FracMap.add (FracMap.single e.ℓ_out e.q.toShrFrac) acc) FracMap.empty)
              (sh_in.map InitShrLeaf.ℓ_out) $$ [Hbag_param Hbag_pool]
          · rw [← shrParamFracFold_add_shrPoolFracFold]
            iapply (shrTokBag_add (GF := GF) γt L S (shrParamFracFold sh_in) (shrPoolFracFold sh_in)
              (sh_in.map InitShrLeaf.ℓ_out)).mpr
            dsimp only [shrPoolFracFold]
            iframe Hbag_param Hbag_pool
          ihave Htoks_full :=
            (list_optShrTok_iff_shrTokBag (GF := GF) (γt := γt) (L := L) (S := S)
              (fun e => e.q.toShrFrac) hb_in.shrs_out_nodup).mpr $$ Hbag_full
          obtain ⟨hL₀, hS₀⟩ := hLS outerLeaf (.head _)
          isplitl [H₁]
          · dsimp only [OwnValLoanFrac, shrs]
            have hpf_eq : shrParamFracFold (outerLeaf :: sh_in.map fun e => { e with isInParam := Bool.false }) =
                FracMap.single ℓ_out q.half.toShrFrac := by
              change FracMap.add (FracMap.single ℓ_out q.half.toShrFrac)
                  (shrParamFracFold (sh_in.map fun e => { e with isInParam := Bool.false })) =
                FracMap.single ℓ_out q.half.toShrFrac
              rw [shrParamFracFold_map_notInParam, FracMap.add_empty]
            rw [hpf_eq]
            iexists q.half, a_pl, u_pl, hv
            isplitl []; · ipureintro; exact ⟨by rw [hL₀], hS₀, rfl, rfl, rfl⟩
            · rw [hL₀, PosFrac.half_toShrFrac]; iframe H₁ Haddr
          · isplitl [H₂ Htoks_full]
            · dsimp only [shrs, BI.bigSepL]
              isplitl [H₂]
              · dsimp only [optShrTok, outerLeaf]; simp only [↓reduceIte]
                iexists a_pl, u_pl, hv; isplitl []; · ipureintro; exact hS₀
                · rw [hL₀, PosFrac.half_toShrFrac]; iframe H₂ Haddr
              · rw [BI.BigSepL.bigSepL_map]
                dsimp only; simp only [Bool.false_eq_true, ↓reduceIte]
                iexact Htoks_full
            · dsimp only [valAllSymBs, symRawShrBagOf]; ipureintro; trivial
  | @pair τ₀ τ₁ v₀ v₁ A₀ A₁ h₀ h₁ hdisj_o ih₀ ih₁ =>
    obtain ⟨v₀_l, v₁_l, hv₀, hv₁, rfl, rfl, hm₀, hm₁⟩ := htm.inv_pair
    obtain ⟨A₀_e, A₁_e, hext_eq, he₀, he₁, hdisj_e, hdisj_es⟩ := InitExtern.inv_pair hext
    dsimp only [llbcShrLeaves] at hsm
    obtain ⟨xs₀, xs₁, rfl, hsm₀, hsm₁⟩ := hsm.split_append
    obtain ⟨m₀, sh₀, sy₀, sb₀, hb₀, hpm₀, hps₀, halloc₀⟩ := ih₀ he₀ hm₀ hsm₀
    obtain ⟨m₁, sh₁, sy₁, sb₁, hb₁, hpm₁, hps₁, halloc₁⟩ := ih₁ he₁ hm₁ hsm₁
    refine ⟨m₀ ++ m₁, sh₀ ++ sh₁, sy₀ ++ sy₁, sb₀ ++ sb₁,
      InitParamBundle.of_pair hext_eq hdisj_e hdisj_es hdisj_o hb₀ hb₁,
      fun r S_sym' hSb hvs hlen => ?_,
      fun r S_sym' hSb => ?_,
      fun L S S_sym' ρ hL hLS hρ hSb => ?_⟩
    · rw [hext_eq r]; dsimp only [llbcMutProjSlotsAt] at hlen ⊢
      exact absProjMutOutputs_append_ent_concreteProjMut (hb₀.projBorrows_len r)
        (hpm₀ r S_sym' fun b hb ho => hSb b (List.mem_append_left _ hb) ho)
        (hpm₁ r S_sym' fun b hb ho => hSb b (List.mem_append_right _ hb) ho) hvs hlen
    · rw [hext_eq r]; dsimp only [adtShrSlotsAt]
      rw [List.flatMap_append, show shrTokAt r (sb₀.flatMap InitSymBLeaf.shrArgs ++ sb₁.flatMap InitSymBLeaf.shrArgs) =
        shrTokAt r (sb₀.flatMap InitSymBLeaf.shrArgs) ++ shrTokAt r (sb₁.flatMap InitSymBLeaf.shrArgs) from by simp [shrTokAt]]
      iintro H
      icases (absProjShrOutputs_append (GF := GF) (γt := γt) (S_sym := S_sym') _ _).mp $$ H with ⟨H₀, H₁⟩
      icases (hps₀ r S_sym' fun b hb ho => hSb b (List.mem_append_left _ hb) ho) $$ H₀ with ⟨Hs₀, Hp₀⟩
      icases (hps₁ r S_sym' fun b hb ho => hSb b (List.mem_append_right _ hb) ho) $$ H₁ with ⟨Hs₁, Hp₁⟩
      isplitl [Hs₀ Hs₁]
      · iapply (rawShrTokBag_append _ _).mpr; iframe Hs₀ Hs₁
      · iapply (concreteProjShr_append _ _).mpr; iframe Hp₀ Hp₁
    · rw [List.map_append]; iintro Hraw
      icases (rawShrTokBag_append (γt := γt) _ _).mp $$ Hraw with ⟨Hr₀, Hr₁⟩
      icases halloc₀ L S S_sym' ρ (fun m hm => hL m (List.mem_append_left _ hm))
        (fun e he => hLS e (List.mem_append_left _ he))
        (fun s hs => hρ s (List.mem_append_left _ hs))
        (fun b hb => hSb b (List.mem_append_left _ hb)) $$ Hr₀ with ⟨Hv₀, Htok₀, Hsb₀⟩
      icases halloc₁ L S S_sym' ρ (fun m hm => hL m (List.mem_append_right _ hm))
        (fun e he => hLS e (List.mem_append_right _ he))
        (fun s hs => hρ s (List.mem_append_right _ hs))
        (fun b hb => hSb b (List.mem_append_right _ hb)) $$ Hr₁ with ⟨Hv₁, Htok₁, Hsb₁⟩
      isplitl [Hv₀ Hv₁]
      · dsimp only [OwnValLoanFrac]
        iexists v₀_l, v₁_l, hv₀, hv₁, shrParamFracFold sh₀, shrParamFracFold sh₁, FracMap.empty, FracMap.empty
        isplitl []; · ipureintro; exact ⟨rfl, rfl, shrParamFracFold_append sh₀ sh₁, (FracMap.empty_add _).symm⟩
        · iframe Hv₀ Hv₁
      · isplitl [Htok₀ Htok₁]
        · iapply BI.BigSepL.bigSepL_append.mpr; iframe Htok₀ Htok₁
        · dsimp only [valAllSymBs]; iapply (symRawShrBagOf_append _ _).mpr; iframe Hsb₀ Hsb₁
  | @symProj τ₀ σ hbor hflat _ hhead hnoRefInRef =>
    obtain ⟨σ_ext, hb⟩ := InitParamBundle.of_symProj (σ := σ) hbor hflat hhead hnoRefInRef hext htm hsm
    have hA_eq : (fun ρ => if τ₀.containsRegion ρ then (([] : List Val), [AbsProj.projLoans σ τ₀ [ρ]]) else ([], [])) =
        (fun r => ([], if τ₀.containsRegion r then [AbsProj.projLoans σ τ₀ [r]] else [])) :=
      funext fun ρ => by cases τ₀.containsRegion ρ <;> rfl
    rw [hA_eq]
    refine ⟨[], [], [⟨σ, τ₀, hv⟩], [_], hb,
      fun r S_sym' hSb hvs hlen => ?_,
      fun r S_sym' hSb => ?_,
      fun L S S_sym' ρ _ _ hρ hSb => ?_⟩
    · have hSb0 := hSb _ (.head _) rfl
      rw [hb.ext_projs_eq r]
      by_cases hcr : τ₀.containsRegion r = Bool.true
      · simp only [List.filter_cons, Bool.true_and, hcr, ↓reduceIte, List.map_cons]
        cases τ₀ with
        | adt s =>
          have hsb : s.hasBorrows = Bool.true := hbor
          simp only [llbcMutProjSlotsAt, hsb, Bool.true_and] at hlen ⊢
          cases hgb : giveBackDataTy? [r] (.adt s) with
          | none =>
            simp only [hgb, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at hlen ⊢
            cases hvs with
            | nil => dsimp only [absProjMutOutputs, concreteProjMut]; rw [hgb]; iintro _; ipureintro; trivial
            | cons _ _ => simp at hlen
          | some _ =>
            simp only [hgb, Option.isSome_some, ↓reduceIte] at hlen ⊢
            cases hvs with
            | nil => simp at hlen
            | cons dv rest =>
              cases rest with
              | cons _ _ => simp at hlen
              | nil =>
                dsimp only [absProjMutOutputs, projMutAtom, concreteProjMut]
                rw [hSb0, hgb]; dsimp only [SymReal.lv]
                iintro ⟨Hpm, _⟩; isplitl [Hpm]; · iexact Hpm
                · ipureintro; trivial
        | sum τ_l τ_r =>
          have hsb : (τ_l.sum τ_r).hasBorrows = Bool.true := hbor
          simp only [llbcMutProjSlotsAt, hsb, Bool.true_and] at hlen ⊢
          cases hgb : giveBackDataTy? [r] (.sum τ_l τ_r) with
          | none =>
            simp only [hgb, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at hlen ⊢
            cases hvs with
            | nil => dsimp only [absProjMutOutputs, concreteProjMut]; rw [hgb]; iintro _; ipureintro; trivial
            | cons _ _ => simp at hlen
          | some _ =>
            simp only [hgb, Option.isSome_some, ↓reduceIte] at hlen ⊢
            cases hvs with
            | nil => simp at hlen
            | cons dv rest =>
              cases rest with
              | cons _ _ => simp at hlen
              | nil =>
                dsimp only [absProjMutOutputs, projMutAtom, concreteProjMut]
                rw [hSb0, hgb]; dsimp only [SymReal.lv]
                iintro ⟨Hpm, _⟩; isplitl [Hpm]; · iexact Hpm
                · ipureintro; trivial
        | _ => simp [Ty.isSymProjHead] at hhead
      · have hcf : τ₀.containsRegion r = Bool.false := Bool.eq_false_iff.mpr hcr
        rw [llbcMutProjSlotsAt_eq_nil_of_containsRegion_false hcf] at hlen ⊢
        simp only [List.filter_cons, Bool.true_and, hcf, Bool.false_eq_true, ↓reduceIte,
          List.filter_nil, List.map_nil]
        cases hvs with | nil => dsimp only [absProjMutOutputs, concreteProjMut]; iintro _; ipureintro; trivial | cons _ _ => simp at hlen
    · have hSb0 := hSb _ (.head _) rfl
      rw [hb.ext_projs_eq r]
      simp only [List.filter_cons, Bool.true_and, List.flatMap_cons, List.flatMap_nil, List.append_nil]
      by_cases hcr : τ₀.containsRegion r = Bool.true
      · simp only [hcr, ↓reduceIte, List.map_cons, absProjShrOutputs, projShrAtom]
        rw [hSb0]; dsimp only [SymReal.shrOrig, SymReal.lv]
        iintro ⟨Hres, _⟩
        iapply (projResShr_iff_rawShrTokBag_concreteProjShr (γt := γt) (r := r) htm hflat hsm).mp
        iexact Hres
      · have hcf : τ₀.containsRegion r = Bool.false := Bool.eq_false_iff.mpr hcr
        rw [shrTokAt_eq_nil_of_containsRegion_false hsm hcf,
          adtShrSlotsAt_eq_nil_of_containsRegion_false hcf]
        simp only [hcf, Bool.false_eq_true, ↓reduceIte, List.filter_nil, List.map_nil, absProjShrOutputs]
        dsimp only [rawShrTokBag, concreteProjShr]
        iintro _; isplitl [] <;> (ipureintro; trivial)
    · have hSb0 := hSb _ (.head _)
      let shrOrig := shrArgs.map fun x => (x.2.1, x.2.2.1, x.2.2.2)
      iintro Hraw
      isplitl []
      · dsimp only [OwnValLoanFrac, shrParamFracFold, List.foldr_nil]
        iexists shrOrig
        ipureintro
        exact ⟨hρ _ (.head _), hSb0, htm.to_symTyMatchesOwn_of_shrTokMatch hflat hsm,
          hsm.to_symShrTokMatch hflat, htm.sizeof_eq, rfl, rfl⟩
      · isplitl []
        · iapply BI.BigSepL.bigSepL_nil.mpr; ipureintro; trivial
        · dsimp only [valAllSymBs, symRawShrBagOf]
          rw [hSb0]; dsimp only [SymReal.shrOrig]
          isplitl [Hraw]
          · iapply (symRawShrTokBag_iff_rawShrTokBag shrOrig).mpr
            have hmap : (shrOrig.map fun y => (y.1, y.2.1.toShrFrac, y.2.2)) =
                shrArgs.map fun x => (x.2.1, x.2.2.1.toShrFrac, x.2.2.2) := by
              dsimp only [shrOrig]; rw [List.map_map]; rfl
            rw [hmap]; iexact Hraw
          · ipureintro; trivial

/-- List-level decomposition across `params : List (Var × Ty)` for Stage 1a `InitSym`. -/
structure InitParamsBundle (params : List (Var × Ty)) (A_ext : RegionVar → List Val × List AbsProj)
    (paramVals : List Val) (A_out : RegionVar → List Val × List AbsProj)
    (arg_llbcs : List LLBC.Val) (arg_hvs : List DataVal)
    (shrArgs : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val))
    (muts : List InitMutLeaf) (paramShrs : List (List InitShrLeaf))
    (syms : List InitSymLeaf) (symBs : List InitSymBLeaf) : Prop where
  len_shrs : paramShrs.length = params.length
  shrArgs_perm : shrArgs.Perm
    ((paramShrs.flatten.map fun e => (e.ρ, e.ℓ_pl, e.q, e.u_pl)) ++ symBs.flatMap InitSymBLeaf.shrArgs)
  shr_match : ∀ e ∈ paramShrs.flatten,
    if e.isUnfolded then
      e.τ.hasBorrows = Bool.true ∧ e.τ.canUnfoldShared = Bool.true ∧
        TyMatchesLLBC e.τ e.u_pl e.hv ∧ e.u_pl.sizeof = e.τ.sizeof ∧
        UnfoldedValMatch syms paramShrs.flatten e.τ e.v_in e.u_pl e.hv
    else
      e.v_in = Val.mkSym e.σ e.τ ∧ e.τ.flatMut = Bool.true ∧ e.τ.noRefInRef = Bool.true ∧
        e.u_pl.sizeof = e.τ.sizeof ∧
        (e.σ, e.τ, e.hv) ∈ syms.map (fun s => (s.σ, s.τ, s.hv)) ∧
        (if e.τ.hasBorrows = Bool.true then
          SymTyMatchesShr e.τ e.u_pl e.hv ∧ e.τ.hasTopRef = Bool.false ∧
            ∃ b ∈ symBs, b.σ = e.σ ∧ b.τ = e.τ ∧ b.hv = e.hv ∧ b.real = .shared e.u_pl []
        else ShrPlainValTy e.τ e.u_pl e.hv)
  sym_ty : ∀ s ∈ syms, DataValHasTy s.hv (eraseTyData s.τ)
  symB_sub_syms : ∀ b ∈ symBs, (b.σ, b.τ, b.hv) ∈ syms.map fun s => (s.σ, s.τ, s.hv)
  mut_noBor : ∀ m ∈ muts, m.τ.hasBorrows = Bool.false
  mut_out : ∀ r, (A_out r).1.flatMap activeLoanMutTys =
    (muts.filter (fun m => m.ρ == r)).map fun m => (m.ℓ_out, m.τ)
  mut_ext : ∀ r, (A_ext r).1.flatMap activeBorrowMutTys =
    (muts.filter (fun m => m.ρ == r)).map fun m => (m.ℓ_ext, m.τ)
  mut_llbc : ∀ r, (params.zip arg_llbcs).flatMap (fun q => llbcLoansAt r q.1.2 q.2) =
    (muts.filter (fun m => m.ρ == r)).map fun m => (m.ℓ_pl, m.τ)
  out_mem : ∀ r w, w ∈ (A_out r).1 ↔
    (∃ e ∈ paramShrs.flatten, e.ρ = r ∧ w = .loanShr e.ℓ_out e.v_in) ∨
    (∃ m ∈ muts, m.ρ = r ∧ w = .loanMut m.ℓ_out m.τ)
  ext_mem : ∀ r w, w ∈ (A_ext r).1 ↔
    (∃ e ∈ paramShrs.flatten, e.ρ = r ∧ w = .borrowShr e.ℓ_ext e.τ) ∨
    (∃ m ∈ muts, m.ρ = r ∧ w = .borrowMut m.ℓ_ext (.ignored m.τ))
  out_projs_eq : ∀ r, (A_out r).2 =
    (symBs.filter fun b => b.isOwned && b.τ.containsRegion r).map fun b => .projLoans b.σ b.τ [r]
  ext_projs_eq : ∀ r, (A_ext r).2 =
    (symBs.filter fun b => b.isOwned && b.τ.containsRegion r).map fun b => .projBorrows b.σ_ext b.τ [r]
  val_syms : ∀ v ∈ paramVals, ∀ σ τ', (σ, τ') ∈ valAllSymTys v → ∃ s ∈ syms, s.σ = σ ∧ s.τ = τ'
  sym_occurs : ∀ s ∈ syms,
    (paramVals.any (fun v => v.containsSym s.σ)) = Bool.true ∨ AbsMap.containsSym A_out s.σ
  param_shr_mem : ∀ {k : Nat} (hk : k < params.length) (hk_v : k < paramVals.length) {ℓ : Loan},
    (paramVals[k]'hk_v).containsBorrowShrRes ℓ = Bool.true →
    ∃ e ∈ paramShrs[k]'(by omega), e.ℓ_out = ℓ
  muts_out_nodup : (muts.map InitMutLeaf.ℓ_out).Nodup
  shrs_out_nodup : (paramShrs.flatten.map InitShrLeaf.ℓ_out).Nodup
  shrs_ext_nodup : (paramShrs.flatten.map InitShrLeaf.ℓ_ext).Nodup
  muts_ext_nodup : (muts.map InitMutLeaf.ℓ_ext).Nodup
  out_mut_shr_disj : ∀ m ∈ muts, ∀ e ∈ paramShrs.flatten, m.ℓ_out ≠ e.ℓ_out
  ext_mut_shr_disj : ∀ m ∈ muts, ∀ e ∈ paramShrs.flatten, m.ℓ_ext ≠ e.ℓ_ext
  syms_nodup : (syms.map InitSymLeaf.σ).Nodup
  symBs_nodup : (symBs.map InitSymBLeaf.σ).Nodup
  symBs_ext_nodup : ((symBs.filter InitSymBLeaf.isOwned).map InitSymBLeaf.σ_ext).Nodup
  bind_syms : ∀ (As : List RegionAbs) (ρ : DataEnv),
    (∀ e ∈ paramShrs.flatten, As.findSome? (fun A => A.vals.findSome? (Val.findSharedLoan? e.ℓ_out)) =
      some e.v_in) →
    let ρ' := (paramVals.zip arg_hvs).foldl
      (fun acc (v_param, hv) => bindValSymsData (v_param.expandShrLoans As) hv acc) ρ
    (∀ s ∈ syms, ρ'.lookup? (.sym s.σ) = some s.hv) ∧
    (∀ y, (∀ s ∈ syms, y ≠ .sym s.σ) → ρ'.lookup? y = ρ.lookup? y)
  valAllSymBs_perm : ∀ (As : List RegionAbs),
    (∀ e ∈ paramShrs.flatten, As.findSome? (fun A => A.vals.findSome? (Val.findSharedLoan? e.ℓ_out)) =
      some e.v_in) →
    (paramVals.flatMap fun v => valAllSymBs (v.expandShrLoans As)).Perm (symBs.map InitSymBLeaf.σ)
  projBorrows_len : ∀ r, ((A_ext r).2.filterMap AbsProj.projBorrowsSlotData?).length =
    ((params.zip arg_llbcs).flatMap fun q => llbcMutProjSlotsAt r q.1.2 q.2).length

private theorem projOutput_containsBorrowShrRes_mem_shrs {Ω : State} {τ : Ty} {v_param : Val}
    {A_ext A_out : RegionVar → List Val × List AbsProj} {v_llbc : LLBC.Val} {hv : DataVal}
    {shrArgs : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val)}
    {muts : List InitMutLeaf} {shrs : List InitShrLeaf} {syms : List InitSymLeaf}
    {symBs : List InitSymBLeaf}
    (hout : ProjOutput Ω τ v_param A_out)
    (hb : InitParamBundle τ A_ext v_param A_out v_llbc hv shrArgs muts shrs syms symBs)
    {ℓ : Loan} (hbor : v_param.containsBorrowShrRes ℓ = Bool.true) :
    ∃ e ∈ shrs, e.ℓ_out = ℓ := by
  have hhas : ∃ ρ, ∃ u ∈ (A_out ρ).1, u.containsLoanShr ℓ = Bool.true := by
    clear hb
    induction hout with
    | symbolic _ _ | «mut» _ _ _ | symProj _ _ _ _ _ => simp [Val.containsBorrowShrRes] at hbor
    | @shared ρ₀ τ₀ σ₀ _ _ _ _ =>
      simp only [Val.containsBorrowShrRes, beq_iff_eq] at hbor; subst hbor
      exact ⟨ρ₀, .loanShr ℓ (Val.mkSym σ₀ τ₀), by simp, by simp [Val.containsLoanShr]⟩
    | @sharedUnfold ρ₀ _ _ v_in _ _ _ _ _ _ _ =>
      simp only [Val.containsBorrowShrRes, beq_iff_eq] at hbor; subst hbor
      exact ⟨ρ₀, .loanShr ℓ v_in, by simp, by simp [Val.containsLoanShr]⟩
    | pair _ _ _ ih₀ ih₁ =>
      simp only [Val.containsBorrowShrRes, Bool.or_eq_true] at hbor
      exact hbor.elim (fun h => let ⟨ρ, u, hu, hl⟩ := ih₀ h; ⟨ρ, u, List.mem_append_left _ hu, hl⟩)
        (fun h => let ⟨ρ, u, hu, hl⟩ := ih₁ h; ⟨ρ, u, List.mem_append_right _ hu, hl⟩)
  obtain ⟨ρ, u, hu, hls⟩ := hhas
  rcases (hb.out_mem ρ u).mp hu with ⟨e, he, _, rfl⟩ | ⟨m, _, _, rfl⟩
  · have hnv : e.v_in.containsLoanShr ℓ = Bool.false := by
      have hm := hb.shr_match e he
      cases hu : e.isUnfolded <;> simp only [hu, Bool.false_eq_true, ↓reduceIte] at hm
      · exact hm.1 ▸ Val.mkSym_containsLoanShr _ _ _
      · exact hm.2.2.2.2.valProps.1 ℓ
    simp only [Val.containsLoanShr, hnv, Bool.or_false, beq_iff_eq] at hls
    exact ⟨e, he, hls.symm⟩
  · simp [Val.containsLoanShr] at hls

private theorem InitParamsBundle.of_cons {p : Var × Ty} {ps : List (Var × Ty)}
    {A₀_e A₁_e : RegionVar → List Val × List AbsProj} {v₀ : Val} {vs : List Val}
    {A₀ A₁ : RegionVar → List Val × List AbsProj} {l₀ : LLBC.Val} {ls : List LLBC.Val}
    {hv₀ : DataVal} {hvs : List DataVal}
    {xs₀ xs₁ : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val)}
    {m₀ m₁ : List InitMutLeaf} {sh₀ : List InitShrLeaf} {psh₁ : List (List InitShrLeaf)}
    {sy₀ sy₁ : List InitSymLeaf} {sb₀ sb₁ : List InitSymBLeaf} {Ω : State}
    (h₀ : ProjOutput Ω p.2 v₀ A₀) (hdisj_e : DisjAbsLoan A₀_e A₁_e)
    (hdisj_es : DisjAbsSym A₀_e A₁_e) (hdisj_o : DisjProjOutputList v₀ A₀ vs A₁)
    (hb₀ : InitParamBundle p.2 A₀_e v₀ A₀ l₀ hv₀ xs₀ m₀ sh₀ sy₀ sb₀)
    (hb₁ : InitParamsBundle ps A₁_e vs A₁ ls hvs xs₁ m₁ psh₁ sy₁ sb₁) :
    InitParamsBundle (p :: ps)
      (fun r => ((A₀_e r).1 ++ (A₁_e r).1, (A₀_e r).2 ++ (A₁_e r).2))
      (v₀ :: vs)
      (fun r => ((A₀ r).1 ++ (A₁ r).1, (A₀ r).2 ++ (A₁ r).2))
      (l₀ :: ls) (hv₀ :: hvs) (xs₀ ++ xs₁) (m₀ ++ m₁) (sh₀ :: psh₁) (sy₀ ++ sy₁) (sb₀ ++ sb₁) := by
  obtain ⟨hso₀, hmo₀, hse₀, hme₀⟩ := hb₀.out_loan_occurs
  have hso₁ : ∀ e ∈ psh₁.flatten, AbsMap.containsLoan A₁ e.ℓ_out := fun e he =>
    ⟨e.ρ, .inl ⟨.loanShr e.ℓ_out e.v_in,
      (hb₁.out_mem e.ρ _).mpr (.inl ⟨e, he, rfl, rfl⟩), by simp [Val.containsLoan]⟩⟩
  have hmo₁ : ∀ m ∈ m₁, AbsMap.containsLoan A₁ m.ℓ_out := fun m hm =>
    ⟨m.ρ, .inl ⟨.loanMut m.ℓ_out m.τ,
      (hb₁.out_mem m.ρ _).mpr (.inr ⟨m, hm, rfl, rfl⟩), by simp [Val.containsLoan]⟩⟩
  have hse₁ : ∀ e ∈ psh₁.flatten, AbsMap.containsLoan A₁_e e.ℓ_ext := fun e he =>
    ⟨e.ρ, .inl ⟨.borrowShr e.ℓ_ext e.τ,
      (hb₁.ext_mem e.ρ _).mpr (.inl ⟨e, he, rfl, rfl⟩), by simp [Val.containsLoan]⟩⟩
  have hme₁ : ∀ m ∈ m₁, AbsMap.containsLoan A₁_e m.ℓ_ext := fun m hm =>
    ⟨m.ρ, .inl ⟨.borrowMut m.ℓ_ext (.ignored m.τ),
      (hb₁.ext_mem m.ρ _).mpr (.inr ⟨m, hm, rfl, rfl⟩), by simp [Val.containsLoan]⟩⟩
  have hsy_disj : ∀ s₀ ∈ sy₀, ∀ s₁ ∈ sy₁, s₀.σ ≠ s₁.σ := fun s₀ hs₀ s₁ hs₁ heq => by
    have hd := hdisj_o.1 s₀.σ (hb₀.sym_occurs s₀ hs₀)
    rcases hb₁.sym_occurs s₁ hs₁ with hc | ha
    · rw [← heq, hd.1] at hc; cases hc
    · exact hd.2 (heq ▸ ha)
  refine ⟨by simp [hb₁.len_shrs], ?_, ?_,
    fun s hs => (List.mem_append.mp hs).elim (hb₀.sym_ty s) (hb₁.sym_ty s),
    fun b hb => (List.mem_append.mp hb).elim
      (fun h => by rw [List.map_append]; exact List.mem_append_left _ (hb₀.symB_sub_syms b h))
      (fun h => by rw [List.map_append]; exact List.mem_append_right _ (hb₁.symB_sub_syms b h)),
    fun m hm => (List.mem_append.mp hm).elim (hb₀.mut_noBor m) (hb₁.mut_noBor m),
    fun r => by simp [List.filter_append, hb₀.mut_out r, hb₁.mut_out r],
    fun r => by simp [List.filter_append, hb₀.mut_ext r, hb₁.mut_ext r],
    fun r => by simp [List.zip_cons_cons, List.filter_append, hb₀.mut_llbc r, hb₁.mut_llbc r],
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    fun As ρ hexp => ?_, fun As hexp => ?_, fun r => ?_⟩
  · simp only [List.flatten_cons, List.map_append, List.flatMap_append]
    refine (List.Perm.append hb₀.shrArgs_perm hb₁.shrArgs_perm).trans ?_
    simp only [List.append_assoc]
    exact .append .rfl (List.perm_append_comm.trans
      (by simp only [List.append_assoc]; exact .append .rfl List.perm_append_comm))
  · intro e he
    rw [List.flatten_cons, List.mem_append] at he
    have hsy_l : ∀ s ∈ sy₀, s ∈ sy₀ ++ sy₁ := fun _ h => List.mem_append_left _ h
    have hsy_r : ∀ s ∈ sy₁, s ∈ sy₀ ++ sy₁ := fun _ h => List.mem_append_right _ h
    have hsh_l : ∀ x ∈ sh₀.map (fun e => (e.ℓ_out, e.ℓ_pl, e.hv, e.τ)),
        x ∈ (sh₀ ++ psh₁.flatten).map (fun e => (e.ℓ_out, e.ℓ_pl, e.hv, e.τ)) := fun x hx => by
      rw [List.map_append]; exact List.mem_append_left _ hx
    have hsh_r : ∀ x ∈ psh₁.flatten.map (fun e => (e.ℓ_out, e.ℓ_pl, e.hv, e.τ)),
        x ∈ (sh₀ ++ psh₁.flatten).map (fun e => (e.ℓ_out, e.ℓ_pl, e.hv, e.τ)) := fun x hx => by
      rw [List.map_append]; exact List.mem_append_right _ hx
    rcases he with h | h
    · have hm₀ := hb₀.shr_match e h
      cases hu : e.isUnfolded <;> simp only [hu, Bool.false_eq_true, ↓reduceIte] at hm₀ ⊢
      · obtain ⟨heq_v, hf, hnr, hsz, hmem, hm⟩ := hm₀
        refine ⟨heq_v, hf, hnr, hsz, by rw [List.map_append]; exact List.mem_append_left _ hmem, ?_⟩
        cases htb : e.τ.hasBorrows
        · simp only [htb, Bool.false_eq_true, ↓reduceIte] at hm ⊢; exact hm
        · simp only [htb, ↓reduceIte] at hm ⊢
          obtain ⟨hs, htr, b, hb, hb_rest⟩ := hm
          exact ⟨hs, htr, b, List.mem_append_left _ hb, hb_rest⟩
      · obtain ⟨h1, h2, h3, h4, h5⟩ := hm₀
        exact ⟨h1, h2, h3, h4, UnfoldedValMatch.mono hsy_l hsh_l h5⟩
    · have hm₁ := hb₁.shr_match e h
      cases hu : e.isUnfolded <;> simp only [hu, Bool.false_eq_true, ↓reduceIte] at hm₁ ⊢
      · obtain ⟨heq_v, hf, hnr, hsz, hmem, hm⟩ := hm₁
        refine ⟨heq_v, hf, hnr, hsz, by rw [List.map_append]; exact List.mem_append_right _ hmem, ?_⟩
        cases htb : e.τ.hasBorrows
        · simp only [htb, Bool.false_eq_true, ↓reduceIte] at hm ⊢; exact hm
        · simp only [htb, ↓reduceIte] at hm ⊢
          obtain ⟨hs, htr, b, hb, hb_rest⟩ := hm
          exact ⟨hs, htr, b, List.mem_append_right _ hb, hb_rest⟩
      · obtain ⟨h1, h2, h3, h4, h5⟩ := hm₁
        exact ⟨h1, h2, h3, h4, UnfoldedValMatch.mono hsy_r hsh_r h5⟩
  · intro r w; rw [List.mem_append, List.flatten_cons, hb₀.out_mem r w, hb₁.out_mem r w]
    constructor
    · rintro ((⟨e, h, hr, hw⟩ | ⟨m, h, hr, hw⟩) | (⟨e, h, hr, hw⟩ | ⟨m, h, hr, hw⟩))
      · exact .inl ⟨e, List.mem_append_left _ h, hr, hw⟩
      · exact .inr ⟨m, List.mem_append_left _ h, hr, hw⟩
      · exact .inl ⟨e, List.mem_append_right _ h, hr, hw⟩
      · exact .inr ⟨m, List.mem_append_right _ h, hr, hw⟩
    · rintro (⟨e, he, hr, hw⟩ | ⟨m, hm, hr, hw⟩)
      · exact (List.mem_append.mp he).elim (fun h => .inl (.inl ⟨e, h, hr, hw⟩)) (fun h => .inr (.inl ⟨e, h, hr, hw⟩))
      · exact (List.mem_append.mp hm).elim (fun h => .inl (.inr ⟨m, h, hr, hw⟩)) (fun h => .inr (.inr ⟨m, h, hr, hw⟩))
  · intro r w; rw [List.mem_append, List.flatten_cons, hb₀.ext_mem r w, hb₁.ext_mem r w]
    constructor
    · rintro ((⟨e, h, hr, hw⟩ | ⟨m, h, hr, hw⟩) | (⟨e, h, hr, hw⟩ | ⟨m, h, hr, hw⟩))
      · exact .inl ⟨e, List.mem_append_left _ h, hr, hw⟩
      · exact .inr ⟨m, List.mem_append_left _ h, hr, hw⟩
      · exact .inl ⟨e, List.mem_append_right _ h, hr, hw⟩
      · exact .inr ⟨m, List.mem_append_right _ h, hr, hw⟩
    · rintro (⟨e, he, hr, hw⟩ | ⟨m, hm, hr, hw⟩)
      · exact (List.mem_append.mp he).elim (fun h => .inl (.inl ⟨e, h, hr, hw⟩)) (fun h => .inr (.inl ⟨e, h, hr, hw⟩))
      · exact (List.mem_append.mp hm).elim (fun h => .inl (.inr ⟨m, h, hr, hw⟩)) (fun h => .inr (.inr ⟨m, h, hr, hw⟩))
  · intro r; simp [List.filter_append, List.map_append, hb₀.out_projs_eq r, hb₁.out_projs_eq r]
  · intro r; simp [List.filter_append, List.map_append, hb₀.ext_projs_eq r, hb₁.ext_projs_eq r]
  · intro v hv σ τ' h_m
    rcases List.mem_cons.mp hv with rfl | hv_tl
    · obtain ⟨s, hs, h1, h2⟩ := hb₀.val_syms σ τ' h_m; exact ⟨s, List.mem_append_left _ hs, h1, h2⟩
    · obtain ⟨s, hs, h1, h2⟩ := hb₁.val_syms v hv_tl σ τ' h_m; exact ⟨s, List.mem_append_right _ hs, h1, h2⟩
  · intro s hs; rcases List.mem_append.mp hs with h₀ | h₁
    · exact (hb₀.sym_occurs s h₀).elim (fun hc => .inl (by simp [hc]))
        (fun ⟨r, hr⟩ => .inr ⟨r, hr.elim
          (fun ⟨w, hw, hc⟩ => .inl ⟨w, List.mem_append_left _ hw, hc⟩)
          (fun ⟨p, hp, hc⟩ => .inr ⟨p, List.mem_append_left _ hp, hc⟩)⟩)
    · exact (hb₁.sym_occurs s h₁).elim (fun hc => .inl (by simp [hc]))
        (fun ⟨r, hr⟩ => .inr ⟨r, hr.elim
          (fun ⟨w, hw, hc⟩ => .inl ⟨w, List.mem_append_right _ hw, hc⟩)
          (fun ⟨p, hp, hc⟩ => .inr ⟨p, List.mem_append_right _ hp, hc⟩)⟩)
  · intro k hk hk_v ℓ hbor
    cases k with
    | zero => exact projOutput_containsBorrowShrRes_mem_shrs h₀ hb₀ hbor
    | succ k' => exact hb₁.param_shr_mem (Nat.succ_lt_succ_iff.mp hk) (Nat.succ_lt_succ_iff.mp hk_v) hbor
  · rw [List.map_append, List.nodup_append]
    refine ⟨hb₀.muts_out_nodup, hb₁.muts_out_nodup, fun _ ha _ hb heq => ?_⟩
    obtain ⟨a, ha_m, rfl⟩ := List.mem_map.mp ha; obtain ⟨b, hb_m, rfl⟩ := List.mem_map.mp hb
    exact (hdisj_o.2 a.ℓ_out (.inr (hmo₀ a ha_m))).2 (heq ▸ hmo₁ b hb_m)
  · simp only [List.flatten_cons, List.map_append, List.nodup_append]
    refine ⟨hb₀.shrs_out_nodup, hb₁.shrs_out_nodup, fun _ ha _ hb heq => ?_⟩
    obtain ⟨a, ha_m, rfl⟩ := List.mem_map.mp ha; obtain ⟨b, hb_m, rfl⟩ := List.mem_map.mp hb
    exact (hdisj_o.2 a.ℓ_out (.inr (hso₀ a ha_m))).2 (heq ▸ hso₁ b hb_m)
  · simp only [List.flatten_cons, List.map_append, List.nodup_append]
    refine ⟨hb₀.shrs_ext_nodup, hb₁.shrs_ext_nodup, fun _ ha _ hb heq => ?_⟩
    obtain ⟨a, ha_m, rfl⟩ := List.mem_map.mp ha; obtain ⟨b, hb_m, rfl⟩ := List.mem_map.mp hb
    exact hdisj_e a.ℓ_ext (hse₀ a ha_m) (heq ▸ hse₁ b hb_m)
  · rw [List.map_append, List.nodup_append]
    refine ⟨hb₀.muts_ext_nodup, hb₁.muts_ext_nodup, fun _ ha _ hb heq => ?_⟩
    obtain ⟨a, ha_m, rfl⟩ := List.mem_map.mp ha; obtain ⟨b, hb_m, rfl⟩ := List.mem_map.mp hb
    exact hdisj_e a.ℓ_ext (hme₀ a ha_m) (heq ▸ hme₁ b hb_m)
  · intro m hm e he heq
    simp only [List.flatten_cons] at he
    rcases List.mem_append.mp hm with hm₀ | hm₁ <;> rcases List.mem_append.mp he with he₀ | he₁
    · exact hb₀.out_mut_shr_disj m hm₀ e he₀ heq
    · exact (hdisj_o.2 m.ℓ_out (.inr (hmo₀ m hm₀))).2 (heq ▸ hso₁ e he₁)
    · exact (hdisj_o.2 e.ℓ_out (.inr (hso₀ e he₀))).2 (heq.symm ▸ hmo₁ m hm₁)
    · exact hb₁.out_mut_shr_disj m hm₁ e he₁ heq
  · intro m hm e he heq
    simp only [List.flatten_cons] at he
    rcases List.mem_append.mp hm with hm₀ | hm₁ <;> rcases List.mem_append.mp he with he₀ | he₁
    · exact hb₀.ext_mut_shr_disj m hm₀ e he₀ heq
    · exact hdisj_e m.ℓ_ext (hme₀ m hm₀) (heq ▸ hse₁ e he₁)
    · exact hdisj_e e.ℓ_ext (hse₀ e he₀) (heq.symm ▸ hme₁ m hm₁)
    · exact hb₁.ext_mut_shr_disj m hm₁ e he₁ heq
  · rw [List.map_append, List.nodup_append]
    refine ⟨hb₀.syms_nodup, hb₁.syms_nodup, fun _ ha _ hb heq => ?_⟩
    obtain ⟨a, ha_m, rfl⟩ := List.mem_map.mp ha; obtain ⟨b, hb_m, rfl⟩ := List.mem_map.mp hb
    exact hsy_disj a ha_m b hb_m heq
  · rw [List.map_append, List.nodup_append]
    refine ⟨hb₀.symBs_nodup, hb₁.symBs_nodup, fun _ ha _ hb heq => ?_⟩
    obtain ⟨a, ha_m, rfl⟩ := List.mem_map.mp ha; obtain ⟨b, hb_m, rfl⟩ := List.mem_map.mp hb
    obtain ⟨sa, hsa_m, hsa_eq⟩ := List.mem_map.mp (hb₀.symB_sub_syms a ha_m)
    obtain ⟨sb, hsb_m, hsb_eq⟩ := List.mem_map.mp (hb₁.symB_sub_syms b hb_m)
    exact hsy_disj sa hsa_m sb hsb_m
      ((congrArg Prod.fst hsa_eq).trans (heq.trans (congrArg Prod.fst hsb_eq).symm))
  · rw [List.filter_append, List.map_append, List.nodup_append]
    refine ⟨hb₀.symBs_ext_nodup, hb₁.symBs_ext_nodup, fun _ ha _ hb heq => ?_⟩
    subst heq
    obtain ⟨a, ha_f, rfl⟩ := List.mem_map.mp ha
    obtain ⟨b, hb_f, heq_ext⟩ := List.mem_map.mp hb
    obtain ⟨ha_m, ha_own⟩ := List.mem_filter.mp ha_f
    obtain ⟨hb_m, hb_own⟩ := List.mem_filter.mp hb_f
    obtain ⟨ra, hra⟩ := Ty.exists_containsRegion_of_hasBorrows a.hasBorrows
    obtain ⟨rb, hrb⟩ := Ty.exists_containsRegion_of_hasBorrows b.hasBorrows
    have hc_a : AbsMap.containsSym A₀_e a.σ_ext :=
      ⟨ra, .inr ⟨.projBorrows a.σ_ext a.τ [ra],
        by rw [hb₀.ext_projs_eq ra]; exact List.mem_map.mpr ⟨a, List.mem_filter.mpr ⟨ha_m, by simp [ha_own, hra]⟩, rfl⟩,
        by simp [AbsProj.containsSym]⟩⟩
    have hc_b : AbsMap.containsSym A₁_e a.σ_ext :=
      ⟨rb, .inr ⟨.projBorrows b.σ_ext b.τ [rb],
        by rw [hb₁.ext_projs_eq rb]; exact List.mem_map.mpr ⟨b, List.mem_filter.mpr ⟨hb_m, by simp [hb_own, hrb]⟩, rfl⟩,
        by simp [AbsProj.containsSym, heq_ext]⟩⟩
    exact (hdisj_es a.σ_ext hc_a) hc_b
  · simp only [List.zip_cons_cons, List.foldl_cons]
    have hb_s₀ := hb₀.bind_syms As ρ (fun e he => hexp e (by simp [List.flatten_cons, he]))
    have hb_s₁ := hb₁.bind_syms As (bindValSymsData (v₀.expandShrLoans As) hv₀ ρ)
      (fun e he => hexp e (by simp [List.flatten_cons, he]))
    refine ⟨fun s hs => ?_, fun y hy => ?_⟩
    · rcases List.mem_append.mp hs with hs₀ | hs₁
      · rw [hb_s₁.2 (.sym s.σ) (fun s₁ hs₁ h => hsy_disj s hs₀ s₁ hs₁ (VarKey.sym.inj h))]
        exact hb_s₀.1 s hs₀
      · exact hb_s₁.1 s hs₁
    · rw [hb_s₁.2 y (fun s₁ hs₁ => hy s₁ (List.mem_append_right _ hs₁)),
        hb_s₀.2 y (fun s₀ hs₀ => hy s₀ (List.mem_append_left _ hs₀))]
  · simp only [List.flatMap_cons, List.map_append]
    exact List.Perm.append
      (hb₀.valAllSymBs_perm As (fun e he => hexp e (by simp [List.flatten_cons, he])))
      (hb₁.valAllSymBs_perm As (fun e he => hexp e (by simp [List.flatten_cons, he])))
  · simp [List.filterMap_append, List.zip_cons_cons, List.flatMap_cons,
      hb₀.projBorrows_len r, hb₁.projBorrows_len r]

theorem InitParamsBundle.exists_of_projOutputList {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {γt : LLBC.ThreadId} {Ω_e Ω_o : State}
    {params : List (Var × Ty)} {A_ext A_out : RegionVar → List Val × List AbsProj}
    {paramVals : List Val} {arg_llbcs : List LLBC.Val} {arg_hvs : List DataVal}
    {shrArgs : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val)}
    (hext : InitExternList Ω_e (params.map Prod.snd) A_ext)
    (hout : ProjOutputList Ω_o (params.map Prod.snd) paramVals A_out)
    (hlen_l : arg_llbcs.length = params.length) (hlen_h : arg_hvs.length = params.length)
    (htm : List.Forall₂ (fun p v_hv => TyMatchesLLBC p.2 v_hv.1 v_hv.2)
      params (arg_llbcs.zip arg_hvs))
    (hsm : ShrTokMatch shrArgs ((params.zip (arg_llbcs.zip arg_hvs)).flatMap
      fun q => llbcShrLeaves q.1.2 q.2.1 q.2.2)) :
    ∃ (muts : List InitMutLeaf) (paramShrs : List (List InitShrLeaf))
        (syms : List InitSymLeaf) (symBs : List InitSymBLeaf),
      InitParamsBundle params A_ext paramVals A_out arg_llbcs arg_hvs shrArgs muts paramShrs syms symBs ∧
      (∀ r (S_sym' : SymCtx), (∀ b ∈ symBs, b.isOwned = Bool.true → S_sym' b.σ_ext = some b.real) →
        ∀ hvs, hvs.length = ((params.zip arg_llbcs).flatMap fun q => llbcMutProjSlotsAt r q.1.2 q.2).length →
          absProjMutOutputs (GF := GF) γt S_sym' (A_ext r).2 hvs ⊢
            concreteProjMut γt r ((params.zip arg_llbcs).flatMap fun q => llbcMutProjSlotsAt r q.1.2 q.2) hvs) ∧
      (∀ r (S_sym' : SymCtx), (∀ b ∈ symBs, b.isOwned = Bool.true → S_sym' b.σ_ext = some b.real) →
        absProjShrOutputs (GF := GF) γt S_sym' (A_ext r).2 ⊢
          rawShrTokBag γt (shrTokAt r (symBs.flatMap InitSymBLeaf.shrArgs)) ∗
            concreteProjShr γt r ((params.zip arg_llbcs).flatMap fun q => adtShrSlotsAt r q.1.2 q.2)) ∧
      (∀ (L : Loan → LLBC.Loan) (S : ShrCtx) (S_sym' : SymCtx) (ρ : DataEnv),
        (∀ m ∈ muts, L m.ℓ_out = m.ℓ_pl) →
        (∀ e ∈ paramShrs.flatten, L e.ℓ_out = e.ℓ_pl ∧ S e.ℓ_out = some (e.u_pl, e.hv)) →
        (∀ s ∈ syms, ρ.lookup? (.sym s.σ) = some s.hv) →
        (∀ b ∈ symBs, S_sym' b.σ = some b.real) →
        rawShrTokBag (GF := GF) γt (shrArgs.map fun x => (x.2.1, x.2.2.1.toShrFrac, x.2.2.2)) ⊢
          ([∗list] q ∈ paramShrs.zip (paramVals.zip (arg_llbcs.zip arg_hvs)),
            OwnValLoanFrac γt L S ρ (shrParamFracFold q.1) FracMap.empty q.2.1 q.2.2.1 q.2.2.2 S_sym') ∗
          ([∗list] e ∈ paramShrs.flatten,
            optShrTok γt L S e.ℓ_out (some (if e.isInParam then e.q.half else e.q).toShrFrac)) ∗
          symRawShrBagOf γt S_sym' (paramVals.flatMap valAllSymBs)) := by
  induction params generalizing A_ext A_out paramVals arg_llbcs arg_hvs shrArgs with
  | nil =>
    cases hext; cases hout
    simp only [List.length_nil, List.length_eq_zero_iff] at hlen_l hlen_h
    subst hlen_l hlen_h
    simp only [List.zip_nil_left, List.flatMap_nil, ShrTokMatch.nil_iff] at hsm
    subst hsm
    refine ⟨[], [], [], [], ?_, fun r S_sym' _ hvs hlen => ?_, fun r S_sym' _ => ?_,
      fun L S S_sym' ρ _ _ _ _ => ?_⟩
    · exact {
        len_shrs := rfl
        shrArgs_perm := .nil
        shr_match := by nofun
        sym_ty := by nofun
        symB_sub_syms := by nofun
        mut_noBor := by nofun
        mut_out := fun _ => rfl
        mut_ext := fun _ => rfl
        mut_llbc := fun _ => rfl
        out_mem := fun _ _ => by simp
        ext_mem := fun _ _ => by simp
        out_projs_eq := fun _ => rfl
        ext_projs_eq := fun _ => rfl
        val_syms := by nofun
        sym_occurs := by nofun
        param_shr_mem := fun hk => nomatch hk
        muts_out_nodup := .nil
        shrs_out_nodup := .nil
        shrs_ext_nodup := .nil
        muts_ext_nodup := .nil
        out_mut_shr_disj := by nofun
        ext_mut_shr_disj := by nofun
        syms_nodup := .nil
        symBs_nodup := .nil
        symBs_ext_nodup := .nil
        bind_syms := fun _ _ _ => ⟨by nofun, fun _ _ => rfl⟩
        valAllSymBs_perm := fun _ _ => .nil
        projBorrows_len := fun _ => rfl }
    · simp only [List.zip_nil_left, List.flatMap_nil] at hlen ⊢
      cases hvs with | nil => dsimp only [absProjMutOutputs, concreteProjMut]; iintro _; ipureintro; trivial | cons _ _ => simp at hlen
    · simp only [List.zip_nil_left, List.flatMap_nil, absProjShrOutputs, shrTokAt, List.filter_nil, List.map_nil, rawShrTokBag, concreteProjShr]
      iintro _; isplitl [] <;> (ipureintro; trivial)
    · simp only [List.zip_nil_left, List.flatten_nil, List.flatMap_nil]
      iintro _
      isplitl []
      · iapply BI.BigSepL.bigSepL_nil.mpr; ipureintro; trivial
      · isplitl []
        · iapply BI.BigSepL.bigSepL_nil.mpr; ipureintro; trivial
        · dsimp only [symRawShrBagOf]; ipureintro; trivial
  | cons p ps ih =>
    cases arg_llbcs with | nil => simp at hlen_l | cons l₀ ls =>
    cases arg_hvs with | nil => simp at hlen_h | cons hv₀ hvs =>
    cases hext with | @cons _ _ A₀_e A₁_e he₀ he₁ hdisj_e hdisj_es =>
    cases hout with | @cons _ _ v₀ vs A₀ A₁ ho₀ ho₁ hdisj_o =>
    cases htm with | cons htm₀ htm₁ =>
    simp only [List.zip_cons_cons, List.flatMap_cons] at hsm
    obtain ⟨xs₀, xs₁, rfl, hsm₀, hsm₁⟩ := hsm.split_append
    obtain ⟨m₀, sh₀, sy₀, sb₀, hb₀, hpm₀, hps₀, halloc₀⟩ :=
      InitParamBundle.exists_of_projOutput (GF := GF) (γt := γt) he₀ ho₀ htm₀ hsm₀
    obtain ⟨m₁, psh₁, sy₁, sb₁, hb₁, hpm₁, hps₁, halloc₁⟩ :=
      ih he₁ ho₁ (Nat.succ.inj hlen_l) (Nat.succ.inj hlen_h) htm₁ hsm₁
    refine ⟨m₀ ++ m₁, sh₀ :: psh₁, sy₀ ++ sy₁, sb₀ ++ sb₁,
      InitParamsBundle.of_cons ho₀ hdisj_e hdisj_es hdisj_o hb₀ hb₁,
      fun r S_sym' hSb hvs hlen => ?_,
      fun r S_sym' hSb => ?_,
      fun L S S_sym' ρ hL hLS hρ hSb => ?_⟩
    · dsimp only [List.zip_cons_cons, List.flatMap_cons] at hlen ⊢
      exact absProjMutOutputs_append_ent_concreteProjMut (hb₀.projBorrows_len r)
        (hpm₀ r S_sym' fun b hb ho => hSb b (List.mem_append_left _ hb) ho)
        (hpm₁ r S_sym' fun b hb ho => hSb b (List.mem_append_right _ hb) ho) hvs hlen
    · simp only [List.zip_cons_cons, List.flatMap_cons]
      rw [List.flatMap_append, show shrTokAt r (sb₀.flatMap InitSymBLeaf.shrArgs ++ sb₁.flatMap InitSymBLeaf.shrArgs) =
        shrTokAt r (sb₀.flatMap InitSymBLeaf.shrArgs) ++ shrTokAt r (sb₁.flatMap InitSymBLeaf.shrArgs) from by simp [shrTokAt]]
      iintro H
      icases (absProjShrOutputs_append (GF := GF) (γt := γt) (S_sym := S_sym') _ _).mp $$ H with ⟨H₀, H₁⟩
      icases (hps₀ r S_sym' fun b hb ho => hSb b (List.mem_append_left _ hb) ho) $$ H₀ with ⟨Hs₀, Hp₀⟩
      icases (hps₁ r S_sym' fun b hb ho => hSb b (List.mem_append_right _ hb) ho) $$ H₁ with ⟨Hs₁, Hp₁⟩
      isplitl [Hs₀ Hs₁]
      · iapply (rawShrTokBag_append _ _).mpr; iframe Hs₀ Hs₁
      · iapply (concreteProjShr_append _ _).mpr; iframe Hp₀ Hp₁
    · rw [List.map_append]; iintro Hraw
      icases (rawShrTokBag_append (γt := γt) _ _).mp $$ Hraw with ⟨Hr₀, Hr₁⟩
      icases halloc₀ L S S_sym' ρ (fun m hm => hL m (List.mem_append_left _ hm))
        (fun e he => hLS e (by simp [List.flatten_cons, he]))
        (fun s hs => hρ s (List.mem_append_left _ hs))
        (fun b hb => hSb b (List.mem_append_left _ hb)) $$ Hr₀ with ⟨Hv₀, Htok₀, Hsb₀⟩
      icases halloc₁ L S S_sym' ρ (fun m hm => hL m (List.mem_append_right _ hm))
        (fun e he => hLS e (by simp [List.flatten_cons, he]))
        (fun s hs => hρ s (List.mem_append_right _ hs))
        (fun b hb => hSb b (List.mem_append_right _ hb)) $$ Hr₁ with ⟨Hvs, Htok₁, Hsb₁⟩
      simp only [List.zip_cons_cons, List.flatten_cons, List.flatMap_cons]
      isplitl [Hv₀ Hvs]
      · dsimp only [BI.bigSepL]; iframe Hv₀ Hvs
      · isplitl [Htok₀ Htok₁]
        · iapply BI.BigSepL.bigSepL_append.mpr; iframe Htok₀ Htok₁
        · iapply (symRawShrBagOf_append _ _).mpr; iframe Hsb₀ Hsb₁


/-! ## Section 3: Stage 1a `InitSym.partialWF_and_loanShr`, `StateProjWF`, and `ExtSymCtxPin` -/

private theorem sum_regions_nodup_ite {regions : List RegionVar} (hnd : regions.Nodup)
    (ρ₀ : RegionVar) (c : Nat) (hc : c ≤ 1) :
    (regions.map (fun r => if r == ρ₀ then c else 0)).sum ≤ 1 := by
  induction regions with
  | nil => simp
  | cons r rs ih =>
    obtain ⟨hnot, hnd_rs⟩ := List.nodup_cons.mp hnd
    simp only [List.map_cons, List.sum_cons]
    by_cases hr : r == ρ₀
    · have heq := beq_iff_eq.mp hr; subst heq
      have hz : (rs.map (fun r' => if r' == r then c else 0)).sum = 0 :=
        list_sum_eq_zero_iff.mpr fun n hn => by
          obtain ⟨r', hr', rfl⟩ := List.mem_map.mp hn
          have hne : (r' == r) = Bool.false := beq_false_of_ne fun h => hnot (h ▸ hr')
          simp [hne]
      simp only [hr, ↓reduceIte, hz, Nat.add_zero]; exact hc
    · simp only [hr, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]; exact ih hnd_rs

private theorem list_sum_pos_exists {α : Type} {xs : List α} {f : α → Nat}
    (hp : 1 ≤ (xs.map f).sum) : ∃ x ∈ xs, 1 ≤ f x := by
  induction xs with
  | nil => simp at hp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons] at hp
    by_cases hx : 1 ≤ f x
    · exact ⟨x, .head _, hx⟩
    · obtain ⟨y, hy, hfy⟩ := ih (by omega)
      exact ⟨y, .tail _ hy, hfy⟩

private theorem projOutput_canUnfoldShared_val_facts {Ω : State} {τ : Ty} {v : Val}
    {A : RegionVar → List Val × List AbsProj}
    (h : ProjOutput Ω τ v A) (hunf : τ.canUnfoldShared = Bool.true) :
    v.canTakeImmBor = Bool.true ∧ v.badInShared = 0 ∧ v.outerLoanShr? = none ∧
    ∀ ℓ, v.countBorrowMut ℓ = 0 := by
  induction h with
  | @symbolic τ₀ σ₀ hnb =>
    cases htb : τ₀.hasBorrows <;>
      simp_all [Val.canTakeImmBor, Val.badInShared, Val.outerLoanShr?, Val.countBorrowMut]
  | shared _ _ _ _ _ | sharedUnfold _ _ _ _ _ _ =>
    simp [Val.canTakeImmBor, Val.badInShared, Val.outerLoanShr?, Val.countBorrowMut]
  | pair _ _ _ ih₀ ih₁ =>
    simp only [Ty.canUnfoldShared, Bool.and_eq_true] at hunf
    obtain ⟨hc₀, hb₀, _, hbm₀⟩ := ih₀ hunf.1
    obtain ⟨hc₁, hb₁, _, hbm₁⟩ := ih₁ hunf.2
    exact ⟨by simp [Val.canTakeImmBor, hc₀, hc₁], by simp [Val.badInShared, hb₀, hb₁], rfl,
      fun ℓ => by simp [Val.countBorrowMut, hbm₀ ℓ, hbm₁ ℓ]⟩
  | «mut» _ _ _ => simp [Ty.canUnfoldShared] at hunf
  | symProj _ _ _ hhead _ =>
    rw [Ty.canUnfoldShared_false_of_isSymProjHead hhead] at hunf; cases hunf

private theorem projOutput_wf_counts {Ω : State} {τ : Ty} {v : Val}
    {A : RegionVar → List Val × List AbsProj}
    (h : ProjOutput Ω τ v A) {regions : List RegionVar} (hnd : regions.Nodup) :
    (v.noStackedLoanShr = Bool.true ∧ v.isEnvVal = Bool.true ∧ v.badLoanShrClean = 0 ∧
      (∀ r w, w ∈ (A r).1 → w.noStackedLoanShr = Bool.true ∧ w.badLoanShrClean = 0) ∧
      (∀ ℓ, v.countLoanShr ℓ = 0 ∧ v.countLoanMut ℓ = 0 ∧
        (regions.map (fun r => listSumCnt (Val.countBorrowMut ℓ) (A r).1)).sum = 0)) ∧
    (∀ σ, v.countSym σ + (regions.map (fun r => listSumCnt (Val.countSym σ) (A r).1)).sum ≤ 1) ∧
    (∀ ℓ, (regions.map (fun r => listSumCnt (Val.countLoanMut ℓ) (A r).1)).sum ≤ 1 ∧
      (regions.map (fun r => listSumCnt (Val.countLoanShr ℓ) (A r).1)).sum ≤ 1 ∧
      v.countBorrowMut ℓ ≤ 1 ∧
      (1 ≤ (regions.map (fun r => listSumCnt (Val.countLoanShr ℓ) (A r).1)).sum →
        (regions.map (fun r => listSumCnt (Val.countLoanMut ℓ) (A r).1)).sum = 0 ∧
        v.countBorrowMut ℓ = 0) ∧
      ∃ τ_c, v.badBorrowShrResTy ℓ τ_c = 0 ∧
        (regions.map (fun r => listSumCnt (Val.badBorrowShrResTy ℓ τ_c) (A r).1)).sum = 0 ∧
        (regions.map (fun r => listSumCnt (Val.badLoanShrTy ℓ τ_c) (A r).1)).sum = 0) := by
  have list_sum_add : ∀ {α : Type} (xs : List α) (f g : α → Nat),
      (xs.map (fun x => f x + g x)).sum = (xs.map f).sum + (xs.map g).sum := by
    intro α xs f g; induction xs with
    | nil => rfl
    | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih]; omega
  induction h with
  | @symbolic τ₀ σ₀ _ _ =>
    have hz0 : ∀ f : Val → Nat, (regions.map (fun _ => listSumCnt f ([] : List Val))).sum = 0 :=
      fun f => list_sum_eq_zero_iff.mpr fun n hn => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp hn; rfl
    refine ⟨⟨rfl, rfl, rfl, (by nofun), fun _ => ⟨rfl, rfl, hz0 _⟩⟩, fun σ => ?_, fun ℓ => ?_⟩
    · rw [hz0]; by_cases h : σ == σ₀ <;> simp [Val.countSym, h]
    · refine ⟨by rw [hz0]; omega, by rw [hz0]; omega, by simp [Val.countBorrowMut],
        fun hp => by rw [hz0] at hp; omega, .unit, rfl, hz0 _, hz0 _⟩
  | @symProj τ₀ σ₀ _ _ _ _ _ =>
    have hz_ite : ∀ (f : Val → Nat),
        (regions.map (fun r => listSumCnt f ((if τ₀.containsRegion r then ([], [AbsProj.projLoans σ₀ τ₀ [r]]) else ([], [])).1))).sum = 0 :=
      fun f => list_sum_eq_zero_iff.mpr fun n hn => by
        obtain ⟨r, _, rfl⟩ := List.mem_map.mp hn
        cases τ₀.containsRegion r <;> rfl
    refine ⟨⟨rfl, rfl, rfl, fun r w hw => by cases hcr : τ₀.containsRegion r <;> simp [hcr] at hw,
      fun _ => ⟨rfl, rfl, hz_ite _⟩⟩, fun σ => ?_, fun ℓ => ?_⟩
    · rw [hz_ite]; by_cases h : σ == σ₀ <;> simp [Val.countSym, h]
    · refine ⟨by rw [hz_ite]; omega, by rw [hz_ite]; omega, by simp [Val.countBorrowMut],
        fun hp => by rw [hz_ite] at hp; omega, .unit, rfl, hz_ite _, hz_ite _⟩
  | @«mut» ρ₀ τ₀ σ₀ ℓ₀ _ _ _ =>
    have hz_ite : ∀ (f : Val → Nat), f (.loanMut ℓ₀ τ₀) = 0 →
        (regions.map (fun r => listSumCnt f (if r == ρ₀ then [.loanMut ℓ₀ τ₀] else []))).sum = 0 :=
      fun f hf => list_sum_eq_zero_iff.mpr fun n hn => by
        obtain ⟨r, _, rfl⟩ := List.mem_map.mp hn
        by_cases hr : r == ρ₀ <;> simp [hr, listSumCnt, hf]
    refine ⟨⟨rfl, rfl, rfl, fun r w hw => by by_cases hr : r == ρ₀ <;> simp_all [Val.noStackedLoanShr, Val.badLoanShrClean],
      fun ℓ => ⟨rfl, rfl, hz_ite _ rfl⟩⟩, fun σ => ?_, fun ℓ => ?_⟩
    · rw [hz_ite _ rfl]; by_cases hs : σ == σ₀ <;> simp [Val.countSym, hs]
    · have hls0 := hz_ite (Val.countLoanShr ℓ) rfl
      refine ⟨?_, by rw [hls0]; omega, by by_cases hl : ℓ == ℓ₀ <;> simp [Val.countBorrowMut, hl],
        fun hp => by rw [hls0] at hp; omega, .unit, rfl, hz_ite _ rfl, hz_ite _ rfl⟩
      have hle : ∀ r, listSumCnt (Val.countLoanMut ℓ) (if r == ρ₀ then [.loanMut ℓ₀ τ₀] else []) =
          if r == ρ₀ then (if ℓ == ℓ₀ then 1 else 0) else 0 := by
        intro r; by_cases hr : r == ρ₀ <;> simp [hr, listSumCnt, Val.countLoanMut]
      simp only [hle]
      exact sum_regions_nodup_ite hnd ρ₀ _ (by by_cases hl : ℓ == ℓ₀ <;> simp [hl])
  | @shared ρ₀ τ₀ σ₀ ℓ₀ _ _ _ _ _ =>
    have hz_ite : ∀ (f : Val → Nat), f (.loanShr ℓ₀ (Val.mkSym σ₀ τ₀)) = 0 →
        (regions.map (fun r => listSumCnt f (if r == ρ₀ then [.loanShr ℓ₀ (Val.mkSym σ₀ τ₀)] else []))).sum = 0 :=
      fun f hf => list_sum_eq_zero_iff.mpr fun n hn => by
        obtain ⟨r, _, rfl⟩ := List.mem_map.mp hn
        by_cases hr : r == ρ₀ <;> simp [hr, listSumCnt, hf]
    have hns_sym : (Val.loanShr ℓ₀ (Val.mkSym σ₀ τ₀)).noStackedLoanShr = Bool.true := by
      cases htb : τ₀.hasBorrows <;> simp [Val.mkSym, htb, Val.noStackedLoanShr, Val.outerLoanShr?]
    have hbc_sym : (Val.loanShr ℓ₀ (Val.mkSym σ₀ τ₀)).badLoanShrClean = 0 := by
      cases htb : τ₀.hasBorrows <;> simp [Val.mkSym, htb, Val.badLoanShrClean, Val.badInShared]
    refine ⟨⟨rfl, rfl, rfl, fun r w hw => by
        by_cases hr : r == ρ₀ <;> simp only [hr, Bool.false_eq_true, ↓reduceIte, List.mem_singleton, List.not_mem_nil] at hw
        subst hw; exact ⟨hns_sym, hbc_sym⟩,
      fun ℓ => ⟨rfl, rfl, hz_ite _ (by cases htb : τ₀.hasBorrows <;> simp [Val.mkSym, htb, Val.countBorrowMut])⟩⟩, fun σ => ?_, fun ℓ => ?_⟩
    · have hle : ∀ r, listSumCnt (Val.countSym σ) (if r == ρ₀ then [.loanShr ℓ₀ (Val.mkSym σ₀ τ₀)] else []) =
          if r == ρ₀ then (if σ == σ₀ then 1 else 0) else 0 := by
        intro r; by_cases hr : r == ρ₀
        · cases htb : τ₀.hasBorrows <;> simp [hr, listSumCnt, Val.mkSym, htb, Val.countSym]
        · simp [hr, listSumCnt]
      simp only [Val.countSym, Nat.zero_add, hle]
      exact sum_regions_nodup_ite hnd ρ₀ _ (by by_cases hs : σ == σ₀ <;> simp [hs])
    · have hlm0 : (regions.map (fun r => listSumCnt (Val.countLoanMut ℓ)
          (if r == ρ₀ then [.loanShr ℓ₀ (Val.mkSym σ₀ τ₀)] else []))).sum = 0 :=
        hz_ite _ (by cases htb : τ₀.hasBorrows <;> simp [Val.mkSym, htb, Val.countLoanMut])
      have hls_le : (regions.map (fun r => listSumCnt (Val.countLoanShr ℓ)
          (if r == ρ₀ then [.loanShr ℓ₀ (Val.mkSym σ₀ τ₀)] else []))).sum ≤ 1 := by
        have hle : ∀ r, listSumCnt (Val.countLoanShr ℓ) (if r == ρ₀ then [.loanShr ℓ₀ (Val.mkSym σ₀ τ₀)] else []) =
            if r == ρ₀ then (if ℓ == ℓ₀ then 1 else 0) else 0 := by
          intro r; by_cases hr : r == ρ₀
          · cases htb : τ₀.hasBorrows <;> simp [hr, listSumCnt, Val.mkSym, htb, Val.countLoanShr]
          · simp [hr, listSumCnt]
        simp only [hle]
        exact sum_regions_nodup_ite hnd ρ₀ _ (by by_cases hl : ℓ == ℓ₀ <;> simp [hl])
      refine ⟨by rw [hlm0]; omega, hls_le, by simp [Val.countBorrowMut], fun _ => ⟨hlm0, rfl⟩, τ₀, ?_, ?_, ?_⟩
      · by_cases hl : ℓ == ℓ₀ <;> simp [Val.badBorrowShrResTy, hl, EqUpToRegions.refl]
      · refine hz_ite _ ?_
        cases htb : τ₀.hasBorrows <;>
          simp [Val.mkSym, htb, Val.badBorrowShrResTy]
      · refine hz_ite _ ?_
        cases htb : τ₀.hasBorrows <;> by_cases hl : ℓ == ℓ₀ <;>
          simp [Val.mkSym, htb, Val.badLoanShrTy, Val.ty, hl, EqUpToRegions.refl]
  | @sharedUnfold ρ₀ τ₀ ℓ₀ v_in A_in _ hunf _ hinner hdisj ih =>
    obtain ⟨⟨hns_in, _, hcl_in, hAw_in, hz_in⟩, hsym_in, hl_in⟩ := ih
    obtain ⟨_, hbis_in, hout_in, hbm_in⟩ := projOutput_canUnfoldShared_val_facts hinner hunf
    have hsum_A : ∀ f : Val → Nat,
        (regions.map (fun r => listSumCnt f ((if r == ρ₀ then [.loanShr ℓ₀ v_in] else []) ++ (A_in r).1))).sum =
        (regions.map (fun r => if r == ρ₀ then f (.loanShr ℓ₀ v_in) else 0)).sum +
        (regions.map (fun r => listSumCnt f (A_in r).1)).sum := by
      intro f
      have hfn : (fun r => listSumCnt f ((if r == ρ₀ then [.loanShr ℓ₀ v_in] else []) ++ (A_in r).1)) =
          (fun r => (if r == ρ₀ then f (.loanShr ℓ₀ v_in) else 0) + listSumCnt f (A_in r).1) := by
        funext r; by_cases hr : r == ρ₀ <;> simp [hr, listSumCnt]
      rw [hfn, list_sum_add]
    have hns_ls : (Val.loanShr ℓ₀ v_in).noStackedLoanShr = Bool.true := by
      simp [Val.noStackedLoanShr, hout_in, hns_in]
    have hbc_ls : (Val.loanShr ℓ₀ v_in).badLoanShrClean = 0 := by
      simp [Val.badLoanShrClean, hbis_in, hcl_in]
    have hz_ite_0 : ∀ f : Val → Nat, f (.loanShr ℓ₀ v_in) = 0 →
        (regions.map (fun r => if r == ρ₀ then f (.loanShr ℓ₀ v_in) else 0)).sum = 0 :=
      fun f hf => list_sum_eq_zero_iff.mpr fun n hn => by
        obtain ⟨r, _, rfl⟩ := List.mem_map.mp hn; by_cases hr : r == ρ₀ <;> simp [hr, hf]
    have hsum_ite_le : ∀ c, c ≤ 1 →
        (regions.map (fun r => if r == ρ₀ then c else 0)).sum ≤ 1 := fun c hc =>
      sum_regions_nodup_ite hnd ρ₀ c hc
    have hsym_v_eq : ∀ σ, (Val.loanShr ℓ₀ v_in).countSym σ = v_in.countSym σ := fun _ => rfl
    have hz_A_in_nl : ∀ (f : Val → Nat), (∀ w, w.containsLoan ℓ₀ = Bool.false → f w = 0) →
        (regions.map (fun r => listSumCnt f (A_in r).1)).sum = 0 := fun f hf =>
      list_sum_eq_zero_iff.mpr fun n hn => by
        obtain ⟨r, _, rfl⟩ := List.mem_map.mp hn
        exact list_sum_eq_zero_iff.mpr fun m hm => by
          obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hm
          exact hf w (Bool.eq_false_iff.mpr fun hc => hdisj.2 ⟨r, .inl ⟨w, hw, hc⟩⟩)
    refine ⟨⟨rfl, rfl, rfl, fun r w hw => ?_, fun ℓ => ⟨rfl, rfl, ?_⟩⟩, fun σ => ?_, fun ℓ => ?_⟩
    · rcases List.mem_append.mp hw with h1 | h2
      · by_cases hr : r == ρ₀ <;> simp only [hr, Bool.false_eq_true, ↓reduceIte, List.mem_singleton, List.not_mem_nil] at h1
        subst h1; exact ⟨hns_ls, hbc_ls⟩
      · exact hAw_in r w h2
    · rw [hsum_A, hz_ite_0 _ (by simp [Val.countBorrowMut, hbm_in ℓ]), (hz_in ℓ).2.2]
    · have h0 := hsym_in σ
      have hz_ite_sym : (regions.map (fun r => if r == ρ₀ then (Val.loanShr ℓ₀ v_in).countSym σ else 0)).sum ≤
          v_in.countSym σ := by
        rw [hsym_v_eq]
        by_cases hc : v_in.countSym σ = 0
        · rw [hc]
          have hhz : (regions.map (fun r => if r == ρ₀ then 0 else 0)).sum = 0 :=
            list_sum_eq_zero_iff.mpr fun n hn => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp hn; simp
          omega
        · have hle1 : v_in.countSym σ ≤ 1 := by omega
          exact Nat.le_trans (hsum_ite_le _ hle1) (Nat.pos_of_ne_zero hc)
      rw [Val.countSym, Nat.zero_add, hsum_A]; omega
    · obtain ⟨hlm_in, hls_in, _, hmix_in, τ_c_in, hbb_in, hbbA_in, hblA_in⟩ := hl_in ℓ
      have hlm_e : (regions.map (fun r => listSumCnt (Val.countLoanMut ℓ)
          ((if r == ρ₀ then [.loanShr ℓ₀ v_in] else []) ++ (A_in r).1))).sum ≤ 1 := by
        rw [hsum_A, hz_ite_0 _ (by simp [Val.countLoanMut, (hz_in ℓ).2.1]), Nat.zero_add]; exact hlm_in
      have hbm_e : (Val.borrowShr ℓ₀ τ₀).countBorrowMut ℓ ≤ 1 := by simp [Val.countBorrowMut]
      by_cases hℓ : ℓ = ℓ₀
      · subst hℓ
        have hls_A0 : (regions.map (fun r => listSumCnt (Val.countLoanShr ℓ) (A_in r).1)).sum = 0 :=
          hz_A_in_nl _ fun _ hw => (val_counts_zero_of_containsLoan_false hw).2.1
        have hls_e : (regions.map (fun r => listSumCnt (Val.countLoanShr ℓ)
            ((if r == ρ₀ then [.loanShr ℓ v_in] else []) ++ (A_in r).1))).sum ≤ 1 := by
          rw [hsum_A, hls_A0, Nat.add_zero]
          have hcnt1 : (Val.loanShr ℓ v_in).countLoanShr ℓ = 1 := by
            simp [Val.countLoanShr, (hz_in ℓ).1]
          rw [hcnt1]; exact hsum_ite_le 1 (Nat.le_refl 1)
        have hlm_z : (regions.map (fun r => listSumCnt (Val.countLoanMut ℓ)
            ((if r == ρ₀ then [.loanShr ℓ v_in] else []) ++ (A_in r).1))).sum = 0 := by
          rw [hsum_A, hz_ite_0 _ (by simp [Val.countLoanMut, (hz_in ℓ).2.1]), Nat.zero_add]
          exact hz_A_in_nl _ fun _ hw => (val_counts_zero_of_containsLoan_false hw).1
        refine ⟨hlm_e, hls_e, hbm_e, fun _ => ⟨hlm_z, by simp [Val.countBorrowMut]⟩, τ₀, ?_, ?_, ?_⟩
        · simp [Val.badBorrowShrResTy, EqUpToRegions.refl]
        · have hv_bb0 : v_in.badBorrowShrResTy ℓ τ₀ = 0 := by
            have := Val.badBorrowShrResTy_le_countBorrowShrRes ℓ τ₀ v_in
            have := (val_counts_zero_of_containsLoan_false hdisj.1).2.2.2; omega
          rw [hsum_A, hz_ite_0 _ (by simp [Val.badBorrowShrResTy, hv_bb0]),
            hz_A_in_nl _ fun w hw => by
              have := Val.badBorrowShrResTy_le_countBorrowShrRes ℓ τ₀ w
              have := (val_counts_zero_of_containsLoan_false hw).2.2.2; omega]
        · have hv_bl0 : v_in.badLoanShrTy ℓ τ₀ = 0 := by
            have := Val.badLoanShrTy_le_countLoanShr ℓ τ₀ v_in; have := (hz_in ℓ).1; omega
          rw [hsum_A, hz_ite_0 _ (by simp [Val.badLoanShrTy, ProjOutput.ty_eqUpToRegions hinner, hv_bl0]),
            hz_A_in_nl _ fun w hw => by
              have := Val.badLoanShrTy_le_countLoanShr ℓ τ₀ w
              have := (val_counts_zero_of_containsLoan_false hw).2.1; omega]
      · have hls_e : (regions.map (fun r => listSumCnt (Val.countLoanShr ℓ)
            ((if r == ρ₀ then [.loanShr ℓ₀ v_in] else []) ++ (A_in r).1))).sum ≤ 1 := by
          rw [hsum_A, hz_ite_0 _ (by simp [Val.countLoanShr, beq_false_of_ne hℓ, (hz_in ℓ).1]), Nat.zero_add]
          exact hls_in
        refine ⟨hlm_e, hls_e, hbm_e, fun hp => ?_, τ_c_in, ?_, ?_, ?_⟩
        · rw [hsum_A, hz_ite_0 _ (by simp [Val.countLoanShr, beq_false_of_ne hℓ, (hz_in ℓ).1]),
            Nat.zero_add] at hp
          exact ⟨by rw [hsum_A, hz_ite_0 _ (by simp [Val.countLoanMut, (hz_in ℓ).2.1]), (hmix_in hp).1],
            by simp [Val.countBorrowMut]⟩
        · simp [Val.badBorrowShrResTy, beq_false_of_ne hℓ]
        · rw [hsum_A, hz_ite_0 _ (by simp [Val.badBorrowShrResTy, hbb_in]), hbbA_in]
        · have hv_bl0 : v_in.badLoanShrTy ℓ τ_c_in = 0 := by
            have := Val.badLoanShrTy_le_countLoanShr ℓ τ_c_in v_in; have := (hz_in ℓ).1; omega
          rw [hsum_A, hz_ite_0 _ (by simp [Val.badLoanShrTy, beq_false_of_ne hℓ, hv_bl0]), hblA_in]
  | @pair τ₀ τ₁ v₀ v₁ A₀ A₁ _ _ hdisj ih₀ ih₁ =>
    obtain ⟨⟨hns₀, hev₀, hcl₀, hAw₀, hz₀⟩, hsym₀, hl₀⟩ := ih₀
    obtain ⟨⟨hns₁, hev₁, hcl₁, hAw₁, hz₁⟩, hsym₁, hl₁⟩ := ih₁
    have hsum_A : ∀ f : Val → Nat,
        (regions.map (fun r => listSumCnt f ((A₀ r).1 ++ (A₁ r).1))).sum =
        (regions.map (fun r => listSumCnt f (A₀ r).1)).sum +
        (regions.map (fun r => listSumCnt f (A₁ r).1)).sum := by
      intro f
      simp only [fun r => listSumCnt_append f (A₀ r).1 (A₁ r).1, list_sum_add]
    have hsym_disj : ∀ σ,
        v₀.countSym σ + (regions.map (fun r => listSumCnt (Val.countSym σ) (A₀ r).1)).sum = 0 ∨
        v₁.countSym σ + (regions.map (fun r => listSumCnt (Val.countSym σ) (A₁ r).1)).sum = 0 := by
      intro σ
      by_cases hp : 1 ≤ v₀.countSym σ + (regions.map (fun r => listSumCnt (Val.countSym σ) (A₀ r).1)).sum
      · right
        have hocc : v₀.containsSym σ = Bool.true ∨ AbsMap.containsSym A₀ σ := by
          by_cases hv : 1 ≤ v₀.countSym σ
          · exact .inl (Val.containsSym_iff_countSym_pos.mpr hv)
          · obtain ⟨r, _, hr_pos⟩ :=
              list_sum_pos_exists (xs := regions) (f := fun r => listSumCnt (Val.countSym σ) (A₀ r).1) (by omega)
            obtain ⟨w, hw, hw_pos⟩ := list_sum_pos_exists (xs := (A₀ r).1) (f := Val.countSym σ) hr_pos
            exact .inr ⟨r, .inl ⟨w, hw, Val.containsSym_iff_countSym_pos.mpr hw_pos⟩⟩
        obtain ⟨hvn₁, han₁⟩ := hdisj.1 σ hocc
        have hv1z : v₁.countSym σ = 0 := Classical.byContradiction fun hne => by
          have hpos : 1 ≤ v₁.countSym σ := Nat.pos_of_ne_zero hne
          rw [Val.containsSym_iff_countSym_pos.mpr hpos] at hvn₁; cases hvn₁
        have ha1z : (regions.map (fun r => listSumCnt (Val.countSym σ) (A₁ r).1)).sum = 0 :=
          list_sum_eq_zero_iff.mpr fun n hn => by
            obtain ⟨r, _, rfl⟩ := List.mem_map.mp hn
            exact list_sum_eq_zero_iff.mpr fun m hm => by
              obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hm
              exact Classical.byContradiction fun hne =>
                han₁ ⟨r, .inl ⟨w, hw, Val.containsSym_iff_countSym_pos.mpr (Nat.pos_of_ne_zero hne)⟩⟩
        omega
      · left; omega
    have hloan_disj : ∀ ℓ,
        (v₀.containsLoan ℓ = Bool.false ∧ ¬ AbsMap.containsLoan A₀ ℓ) ∨
        (v₁.containsLoan ℓ = Bool.false ∧ ¬ AbsMap.containsLoan A₁ ℓ) := by
      intro ℓ
      by_cases hc : v₀.containsLoan ℓ = Bool.true ∨ AbsMap.containsLoan A₀ ℓ
      · exact .inr (hdisj.2 ℓ hc)
      · exact .inl ⟨Bool.eq_false_iff.mpr (fun h => hc (.inl h)), fun h => hc (.inr h)⟩
    refine ⟨⟨by simp [Val.noStackedLoanShr, hns₀, hns₁], by simp [Val.isEnvVal, hev₀, hev₁],
      by simp [Val.badLoanShrClean, hcl₀, hcl₁],
      fun r w hw => (List.mem_append.mp hw).elim (hAw₀ r w) (hAw₁ r w),
      fun ℓ => ⟨by simp [Val.countLoanShr, (hz₀ ℓ).1, (hz₁ ℓ).1],
        by simp [Val.countLoanMut, (hz₀ ℓ).2.1, (hz₁ ℓ).2.1],
        by rw [hsum_A, (hz₀ ℓ).2.2, (hz₁ ℓ).2.2]⟩⟩,
      fun σ => ?_, fun ℓ => ?_⟩
    · rw [show (Val.pair v₀ v₁).countSym σ = v₀.countSym σ + v₁.countSym σ from rfl, hsum_A]
      have h0 := hsym₀ σ; have h1 := hsym₁ σ
      rcases hsym_disj σ with hz | hz <;> omega
    · obtain ⟨hlm₀, hls₀, hbm₀, hmix₀, τ₀_c, hbb₀, hbbA₀, hbl₀⟩ := hl₀ ℓ
      obtain ⟨hlm₁, hls₁, hbm₁, hmix₁, τ₁_c, hbb₁, hbbA₁, hbl₁⟩ := hl₁ ℓ
      have hz_abs : ∀ {A : RegionVar → List Val × List AbsProj}, ¬ AbsMap.containsLoan A ℓ →
          ∀ (f : Val → Nat), (∀ w, w.containsLoan ℓ = Bool.false → f w = 0) →
          (regions.map (fun r => listSumCnt f (A r).1)).sum = 0 := fun hnot f hf =>
        list_sum_eq_zero_iff.mpr fun n hn => by
          obtain ⟨r, _, rfl⟩ := List.mem_map.mp hn
          exact list_sum_eq_zero_iff.mpr fun m hm => by
            obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hm
            exact hf w (Bool.eq_false_iff.mpr fun hc => hnot ⟨r, .inl ⟨w, hw, hc⟩⟩)
      have hz_lm : ∀ w : Val, w.containsLoan ℓ = Bool.false → w.countLoanMut ℓ = 0 :=
        fun w hw => (val_counts_zero_of_containsLoan_false hw).1
      have hz_ls : ∀ w : Val, w.containsLoan ℓ = Bool.false → w.countLoanShr ℓ = 0 :=
        fun w hw => (val_counts_zero_of_containsLoan_false hw).2.1
      have hz_bm : ∀ w : Val, w.containsLoan ℓ = Bool.false → w.countBorrowMut ℓ = 0 :=
        fun w hw => (val_counts_zero_of_containsLoan_false hw).2.2.1
      have hz_bl : ∀ τ_r (w : Val), w.containsLoan ℓ = Bool.false → w.badLoanShrTy ℓ τ_r = 0 := fun τ_r w hw => by
        have hle := Val.badLoanShrTy_le_countLoanShr ℓ τ_r w; have := hz_ls w hw; omega
      have hz_bb : ∀ τ_r (w : Val), w.containsLoan ℓ = Bool.false → w.badBorrowShrResTy ℓ τ_r = 0 := fun τ_r w hw => by
        have hle := Val.badBorrowShrResTy_le_countBorrowShrRes ℓ τ_r w
        have := (val_counts_zero_of_containsLoan_false hw).2.2.2; omega
      rcases hloan_disj ℓ with ⟨hv₀_nl, hA₀_nl⟩ | ⟨hv₁_nl, hA₁_nl⟩
      · have a0 := hz_abs hA₀_nl _ hz_lm; have b0 := hz_abs hA₀_nl _ hz_ls; have c0 := hz_bm v₀ hv₀_nl
        refine ⟨by rw [hsum_A, a0]; omega, by rw [hsum_A, b0]; omega,
          by change v₀.countBorrowMut ℓ + v₁.countBorrowMut ℓ ≤ 1; omega,
          fun hp => ?_, τ₁_c,
          by change v₀.badBorrowShrResTy ℓ τ₁_c + v₁.badBorrowShrResTy ℓ τ₁_c = 0; rw [hz_bb _ v₀ hv₀_nl, hbb₁],
          by rw [hsum_A, hz_abs hA₀_nl _ (hz_bb τ₁_c), hbbA₁],
          by rw [hsum_A, hz_abs hA₀_nl _ (hz_bl τ₁_c), hbl₁]⟩
        rw [hsum_A, b0, Nat.zero_add] at hp
        obtain ⟨hm1, hb1⟩ := hmix₁ hp
        exact ⟨by rw [hsum_A, a0, hm1], by change v₀.countBorrowMut ℓ + v₁.countBorrowMut ℓ = 0; omega⟩
      · have a1 := hz_abs hA₁_nl _ hz_lm; have b1 := hz_abs hA₁_nl _ hz_ls; have c1 := hz_bm v₁ hv₁_nl
        refine ⟨by rw [hsum_A, a1]; omega, by rw [hsum_A, b1]; omega,
          by change v₀.countBorrowMut ℓ + v₁.countBorrowMut ℓ ≤ 1; omega,
          fun hp => ?_, τ₀_c,
          by change v₀.badBorrowShrResTy ℓ τ₀_c + v₁.badBorrowShrResTy ℓ τ₀_c = 0; rw [hbb₀, hz_bb _ v₁ hv₁_nl],
          by rw [hsum_A, hbbA₀, hz_abs hA₁_nl _ (hz_bb τ₀_c)],
          by rw [hsum_A, hbl₀, hz_abs hA₁_nl _ (hz_bl τ₀_c)]⟩
        rw [hsum_A, b1, Nat.add_zero] at hp
        obtain ⟨hm0, hb0⟩ := hmix₀ hp
        exact ⟨by rw [hsum_A, hm0, a1], by change v₀.countBorrowMut ℓ + v₁.countBorrowMut ℓ = 0; omega⟩

private theorem projOutputList_wf_counts {Ω : State} {τs : List Ty} {vs : List Val}
    {A : RegionVar → List Val × List AbsProj} (h : ProjOutputList Ω τs vs A)
    {regions : List RegionVar} (hnd : regions.Nodup) :
    ((∀ v ∈ vs, v.noStackedLoanShr = Bool.true ∧ v.isEnvVal = Bool.true ∧ v.badLoanShrClean = 0) ∧
      (∀ r w, w ∈ (A r).1 → w.noStackedLoanShr = Bool.true ∧ w.badLoanShrClean = 0) ∧
      (∀ ℓ, listSumCnt (Val.countLoanShr ℓ) vs = 0 ∧ listSumCnt (Val.countLoanMut ℓ) vs = 0 ∧
        (regions.map (fun r => listSumCnt (Val.countBorrowMut ℓ) (A r).1)).sum = 0)) ∧
    (∀ σ, listSumCnt (Val.countSym σ) vs + (regions.map (fun r => listSumCnt (Val.countSym σ) (A r).1)).sum ≤ 1) ∧
    (∀ ℓ, (regions.map (fun r => listSumCnt (Val.countLoanMut ℓ) (A r).1)).sum ≤ 1 ∧
      (regions.map (fun r => listSumCnt (Val.countLoanShr ℓ) (A r).1)).sum ≤ 1 ∧
      listSumCnt (Val.countBorrowMut ℓ) vs ≤ 1 ∧
      (1 ≤ (regions.map (fun r => listSumCnt (Val.countLoanShr ℓ) (A r).1)).sum →
        (regions.map (fun r => listSumCnt (Val.countLoanMut ℓ) (A r).1)).sum = 0 ∧
        listSumCnt (Val.countBorrowMut ℓ) vs = 0) ∧
      ∃ τ_c, listSumCnt (Val.badBorrowShrResTy ℓ τ_c) vs = 0 ∧
        (regions.map (fun r => listSumCnt (Val.badBorrowShrResTy ℓ τ_c) (A r).1)).sum = 0 ∧
        (regions.map (fun r => listSumCnt (Val.badLoanShrTy ℓ τ_c) (A r).1)).sum = 0) := by
  have list_sum_add : ∀ {α : Type} (xs : List α) (f g : α → Nat),
      (xs.map (fun x => f x + g x)).sum = (xs.map f).sum + (xs.map g).sum := by
    intro α xs f g; induction xs with
    | nil => rfl
    | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih]; omega
  induction h with
  | nil =>
    have hz0 : ∀ f : Val → Nat, (regions.map (fun _ => listSumCnt f ([] : List Val))).sum = 0 :=
      fun f => list_sum_eq_zero_iff.mpr fun n hn => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp hn; rfl
    refine ⟨⟨by nofun, by nofun, fun _ => ⟨rfl, rfl, hz0 _⟩⟩, fun _ => by rw [hz0]; simp [listSumCnt], fun _ => ?_⟩
    exact ⟨by rw [hz0]; omega, by rw [hz0]; omega, by simp [listSumCnt],
      fun hp => by rw [hz0] at hp; omega, .unit, rfl, hz0 _, hz0 _⟩
  | @cons τ₀ τs₀ v₀ vs₁ A₀ A₁ h₀ h₁ hdisj ih₁ =>
    obtain ⟨⟨hns₀, hev₀, hcl₀, hAw₀, hz₀⟩, hsym₀, hl₀⟩ := projOutput_wf_counts h₀ hnd
    obtain ⟨⟨hv₁_all, hAw₁, hz₁⟩, hsym₁, hl₁⟩ := ih₁
    have hsum_A : ∀ f : Val → Nat,
        (regions.map (fun r => listSumCnt f ((A₀ r).1 ++ (A₁ r).1))).sum =
        (regions.map (fun r => listSumCnt f (A₀ r).1)).sum +
        (regions.map (fun r => listSumCnt f (A₁ r).1)).sum :=
      fun f => by simp only [fun r => listSumCnt_append f (A₀ r).1 (A₁ r).1, list_sum_add]
    have hsum_v : ∀ f : Val → Nat, listSumCnt f (v₀ :: vs₁) = f v₀ + listSumCnt f vs₁ :=
      fun f => by simp [listSumCnt]
    refine ⟨⟨fun v hv => (List.mem_cons.mp hv).elim (fun h => h ▸ ⟨hns₀, hev₀, hcl₀⟩) (hv₁_all v),
      fun r w hw => (List.mem_append.mp hw).elim (hAw₀ r w) (hAw₁ r w),
      fun ℓ => ⟨by rw [hsum_v, (hz₀ ℓ).1, (hz₁ ℓ).1], by rw [hsum_v, (hz₀ ℓ).2.1, (hz₁ ℓ).2.1],
        by rw [hsum_A, (hz₀ ℓ).2.2, (hz₁ ℓ).2.2]⟩⟩, fun σ => ?_, fun ℓ => ?_⟩
    · rw [hsum_v, hsum_A]
      have h0 := hsym₀ σ; have h1 := hsym₁ σ
      by_cases hp : 1 ≤ v₀.countSym σ + (regions.map (fun r => listSumCnt (Val.countSym σ) (A₀ r).1)).sum
      · have hocc : v₀.containsSym σ = Bool.true ∨ AbsMap.containsSym A₀ σ := by
          by_cases hv : 1 ≤ v₀.countSym σ
          · exact .inl (Val.containsSym_iff_countSym_pos.mpr hv)
          · obtain ⟨r, _, hr_p⟩ := list_sum_pos_exists (xs := regions) (f := fun r => listSumCnt (Val.countSym σ) (A₀ r).1) (by omega)
            obtain ⟨w, hw, hw_p⟩ := list_sum_pos_exists (xs := (A₀ r).1) (f := Val.countSym σ) hr_p
            exact .inr ⟨r, .inl ⟨w, hw, Val.containsSym_iff_countSym_pos.mpr hw_p⟩⟩
        obtain ⟨hvn₁, han₁⟩ := hdisj.1 σ hocc
        have hv1z : listSumCnt (Val.countSym σ) vs₁ = 0 := list_sum_eq_zero_iff.mpr fun n hn => by
          obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hn
          exact Classical.byContradiction fun hne => by
            have hall := List.any_eq_false.mp hvn₁ w hw
            simp [Val.containsSym_iff_countSym_pos.mpr (Nat.pos_of_ne_zero hne)] at hall
        have ha1z : (regions.map (fun r => listSumCnt (Val.countSym σ) (A₁ r).1)).sum = 0 :=
          list_sum_eq_zero_iff.mpr fun n hn => by
            obtain ⟨r, _, rfl⟩ := List.mem_map.mp hn
            exact list_sum_eq_zero_iff.mpr fun m hm => by
              obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hm
              exact Classical.byContradiction fun hne =>
                han₁ ⟨r, .inl ⟨w, hw, Val.containsSym_iff_countSym_pos.mpr (Nat.pos_of_ne_zero hne)⟩⟩
        omega
      · omega
    · obtain ⟨hlm₀, hls₀, hbm₀, hmix₀, τ₀_c, hbb₀, hbbA₀, hbl₀⟩ := hl₀ ℓ
      obtain ⟨hlm₁, hls₁, hbm₁, hmix₁, τ₁_c, hbb₁, hbbA₁, hbl₁⟩ := hl₁ ℓ
      have hz_abs : ∀ {A : RegionVar → List Val × List AbsProj}, ¬ AbsMap.containsLoan A ℓ →
          ∀ (f : Val → Nat), (∀ w, w.containsLoan ℓ = Bool.false → f w = 0) →
          (regions.map (fun r => listSumCnt f (A r).1)).sum = 0 := fun hnot f hf =>
        list_sum_eq_zero_iff.mpr fun n hn => by
          obtain ⟨r, _, rfl⟩ := List.mem_map.mp hn
          exact list_sum_eq_zero_iff.mpr fun m hm => by
            obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hm
            exact hf w (Bool.eq_false_iff.mpr fun hc => hnot ⟨r, .inl ⟨w, hw, hc⟩⟩)
      have hz_vs : (vs₁.any (fun v => v.containsLoan ℓ)) = Bool.false →
          ∀ (f : Val → Nat), (∀ w, w.containsLoan ℓ = Bool.false → f w = 0) → listSumCnt f vs₁ = 0 :=
        fun hnot f hf => list_sum_eq_zero_iff.mpr fun n hn => by
          obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hn
          exact hf w (Bool.eq_false_iff.mpr fun hc => by have h := List.any_eq_false.mp hnot w hw; simp [hc] at h)
      have hz_lm : ∀ w : Val, w.containsLoan ℓ = Bool.false → w.countLoanMut ℓ = 0 := fun _ hw => (val_counts_zero_of_containsLoan_false hw).1
      have hz_ls : ∀ w : Val, w.containsLoan ℓ = Bool.false → w.countLoanShr ℓ = 0 := fun _ hw => (val_counts_zero_of_containsLoan_false hw).2.1
      have hz_bm : ∀ w : Val, w.containsLoan ℓ = Bool.false → w.countBorrowMut ℓ = 0 := fun _ hw => (val_counts_zero_of_containsLoan_false hw).2.2.1
      have hz_bl : ∀ τ_r (w : Val), w.containsLoan ℓ = Bool.false → w.badLoanShrTy ℓ τ_r = 0 := fun τ_r w hw => by
        have := Val.badLoanShrTy_le_countLoanShr ℓ τ_r w; have := hz_ls w hw; omega
      have hz_bb : ∀ τ_r (w : Val), w.containsLoan ℓ = Bool.false → w.badBorrowShrResTy ℓ τ_r = 0 := fun τ_r w hw => by
        have := Val.badBorrowShrResTy_le_countBorrowShrRes ℓ τ_r w; have := (val_counts_zero_of_containsLoan_false hw).2.2.2; omega
      by_cases hc₀ : v₀.containsLoan ℓ = Bool.true ∨ AbsMap.containsLoan A₀ ℓ
      · obtain ⟨hvs₁_nl, hA₁_nl⟩ := hdisj.2 ℓ hc₀
        have a1 := hz_abs hA₁_nl _ hz_lm; have b1 := hz_abs hA₁_nl _ hz_ls; have c1 := hz_vs hvs₁_nl _ hz_bm
        refine ⟨by rw [hsum_A, a1]; omega, by rw [hsum_A, b1]; omega, by rw [hsum_v, c1]; omega,
          fun hp => ?_, τ₀_c, by rw [hsum_v, hbb₀, hz_vs hvs₁_nl _ (hz_bb τ₀_c)],
          by rw [hsum_A, hbbA₀, hz_abs hA₁_nl _ (hz_bb τ₀_c)],
          by rw [hsum_A, hbl₀, hz_abs hA₁_nl _ (hz_bl τ₀_c)]⟩
        rw [hsum_A, b1, Nat.add_zero] at hp
        obtain ⟨hm0, hb0⟩ := hmix₀ hp
        exact ⟨by rw [hsum_A, hm0, a1], by rw [hsum_v, hb0, c1]⟩
      · have hv₀_nl : v₀.containsLoan ℓ = Bool.false := Bool.eq_false_iff.mpr fun h => hc₀ (.inl h)
        have hA₀_nl : ¬ AbsMap.containsLoan A₀ ℓ := fun h => hc₀ (.inr h)
        have a0 := hz_abs hA₀_nl _ hz_lm; have b0 := hz_abs hA₀_nl _ hz_ls; have c0 := hz_bm v₀ hv₀_nl
        refine ⟨by rw [hsum_A, a0]; omega, by rw [hsum_A, b0]; omega, by rw [hsum_v, c0]; omega,
          fun hp => ?_, τ₁_c, by rw [hsum_v, hz_bb τ₁_c v₀ hv₀_nl, hbb₁],
          by rw [hsum_A, hz_abs hA₀_nl _ (hz_bb τ₁_c), hbbA₁],
          by rw [hsum_A, hz_abs hA₀_nl _ (hz_bl τ₁_c), hbl₁]⟩
        rw [hsum_A, b0, Nat.zero_add] at hp
        obtain ⟨hm1, hb1⟩ := hmix₁ hp
        exact ⟨by rw [hsum_A, a0, hm1], by rw [hsum_v, c0, hb1]⟩

private theorem initExtern_wf_counts {Ω : State} {τ : Ty} {A : RegionVar → List Val × List AbsProj}
    (h : InitExtern Ω τ A) {regions : List RegionVar} (hnd : regions.Nodup) :
    (∀ r w, w ∈ (A r).1 → w.noStackedLoanShr = Bool.true ∧ w.badLoanShrClean = 0) ∧
    (∀ σ, (regions.map (fun r => listSumCnt (Val.countSym σ) (A r).1)).sum = 0) ∧
    (∀ ℓ, (regions.map (fun r => listSumCnt (Val.countLoanMut ℓ) (A r).1)).sum = 0 ∧
      (regions.map (fun r => listSumCnt (Val.countLoanShr ℓ) (A r).1)).sum = 0 ∧
      (regions.map (fun r => listSumCnt (Val.countBorrowMut ℓ) (A r).1)).sum ≤ 1 ∧
      ∃ τ_e, (regions.map (fun r => listSumCnt (Val.badBorrowShrResTy ℓ τ_e) (A r).1)).sum = 0) := by
  have list_sum_add : ∀ {α : Type} (xs : List α) (f g : α → Nat),
      (xs.map (fun x => f x + g x)).sum = (xs.map f).sum + (xs.map g).sum := by
    intro α xs f g; induction xs with
    | nil => rfl
    | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih]; omega
  induction h with
  | symbolic _ =>
    have hz0 : ∀ f : Val → Nat, (regions.map (fun _ => listSumCnt f ([] : List Val))).sum = 0 :=
      fun f => list_sum_eq_zero_iff.mpr fun n hn => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp hn; rfl
    exact ⟨by nofun, fun _ => hz0 _, fun _ => ⟨hz0 _, hz0 _, by rw [hz0]; omega, .unit, hz0 _⟩⟩
  | @symProj τ₀ σ_ext _ _ _ _ _ =>
    have hz_ite : ∀ (f : Val → Nat),
        (regions.map (fun r => listSumCnt f ((if τ₀.containsRegion r then ([], [AbsProj.projBorrows σ_ext τ₀ [r]]) else ([], [])).1))).sum = 0 :=
      fun f => list_sum_eq_zero_iff.mpr fun n hn => by
        obtain ⟨r, _, rfl⟩ := List.mem_map.mp hn
        cases τ₀.containsRegion r <;> rfl
    exact ⟨fun r w hw => by cases hcr : τ₀.containsRegion r <;> simp [hcr] at hw,
      fun _ => hz_ite _, fun _ => ⟨hz_ite _, hz_ite _, by rw [hz_ite]; omega, .unit, hz_ite _⟩⟩
  | @shared ρ₀ τ₀ ℓ₀ _ _ =>
    have hz_ite : ∀ (f : Val → Nat), f (.borrowShr ℓ₀ τ₀) = 0 →
        (regions.map (fun r => listSumCnt f ((if r == ρ₀ then ([.borrowShr ℓ₀ τ₀], ([] : List AbsProj)) else ([], [])).1))).sum = 0 :=
      fun f hf => list_sum_eq_zero_iff.mpr fun n hn => by
        obtain ⟨r, _, rfl⟩ := List.mem_map.mp hn; by_cases hr : r == ρ₀ <;> simp [hr, listSumCnt, hf]
    refine ⟨fun r w hw => by by_cases hr : r == ρ₀ <;> simp_all [Val.noStackedLoanShr, Val.badLoanShrClean],
      fun _ => hz_ite _ rfl, fun ℓ => ⟨hz_ite _ rfl, hz_ite _ rfl, by rw [hz_ite _ rfl]; omega, τ₀, ?_⟩⟩
    exact hz_ite _ (by by_cases hl : ℓ == ℓ₀ <;> simp [Val.badBorrowShrResTy, hl, EqUpToRegions.refl])
  | @sharedOpaque ρ₀ τ₀ ℓ₀ _ _ _ _ _ =>
    have hz_ite : ∀ (f : Val → Nat), f (.borrowShr ℓ₀ τ₀) = 0 →
        (regions.map (fun r => listSumCnt f ((if r == ρ₀ then ([.borrowShr ℓ₀ τ₀], ([] : List AbsProj)) else ([], [])).1))).sum = 0 :=
      fun f hf => list_sum_eq_zero_iff.mpr fun n hn => by
        obtain ⟨r, _, rfl⟩ := List.mem_map.mp hn; by_cases hr : r == ρ₀ <;> simp [hr, listSumCnt, hf]
    refine ⟨fun r w hw => by by_cases hr : r == ρ₀ <;> simp_all [Val.noStackedLoanShr, Val.badLoanShrClean],
      fun _ => hz_ite _ rfl, fun ℓ => ⟨hz_ite _ rfl, hz_ite _ rfl, by rw [hz_ite _ rfl]; omega, τ₀, ?_⟩⟩
    exact hz_ite _ (by by_cases hl : ℓ == ℓ₀ <;> simp [Val.badBorrowShrResTy, hl, EqUpToRegions.refl])
  | @sharedUnfold ρ₀ τ₀ ℓ₀ A_in _ _ _ _ hdisj ih =>
    obtain ⟨hAw_in, hsym_in, hl_in⟩ := ih
    have hsum_A : ∀ f : Val → Nat,
        (regions.map (fun r => listSumCnt f ((if r == ρ₀ then [.borrowShr ℓ₀ τ₀] else []) ++ (A_in r).1))).sum =
        (regions.map (fun r => if r == ρ₀ then f (.borrowShr ℓ₀ τ₀) else 0)).sum +
        (regions.map (fun r => listSumCnt f (A_in r).1)).sum := by
      intro f
      have hfn : (fun r => listSumCnt f ((if r == ρ₀ then [.borrowShr ℓ₀ τ₀] else []) ++ (A_in r).1)) =
          (fun r => (if r == ρ₀ then f (.borrowShr ℓ₀ τ₀) else 0) + listSumCnt f (A_in r).1) := by
        funext r; by_cases hr : r == ρ₀ <;> simp [hr, listSumCnt]
      rw [hfn, list_sum_add]
    have hz_ite_0 : ∀ f : Val → Nat, f (.borrowShr ℓ₀ τ₀) = 0 →
        (regions.map (fun r => if r == ρ₀ then f (.borrowShr ℓ₀ τ₀) else 0)).sum = 0 :=
      fun f hf => list_sum_eq_zero_iff.mpr fun n hn => by
        obtain ⟨r, _, rfl⟩ := List.mem_map.mp hn; by_cases hr : r == ρ₀ <;> simp [hr, hf]
    refine ⟨fun r w hw => ?_, fun σ => ?_, fun ℓ => ?_⟩
    · rcases List.mem_append.mp hw with h1 | h2
      · by_cases hr : r == ρ₀ <;> simp_all [Val.noStackedLoanShr, Val.badLoanShrClean]
      · exact hAw_in r w h2
    · rw [hsum_A, hz_ite_0 _ rfl, hsym_in σ]
    · obtain ⟨hlm_in, hls_in, hbm_in, τ_e_in, hbb_in⟩ := hl_in ℓ
      refine ⟨by rw [hsum_A, hz_ite_0 _ rfl, hlm_in], by rw [hsum_A, hz_ite_0 _ rfl, hls_in],
        by rw [hsum_A, hz_ite_0 _ rfl, Nat.zero_add]; exact hbm_in, ?_⟩
      by_cases hℓ : ℓ = ℓ₀
      · subst hℓ
        refine ⟨τ₀, ?_⟩
        have hA0 : (regions.map (fun r => listSumCnt (Val.badBorrowShrResTy ℓ τ₀) (A_in r).1)).sum = 0 :=
          list_sum_eq_zero_iff.mpr fun n hn => by
            obtain ⟨r, _, rfl⟩ := List.mem_map.mp hn
            exact list_sum_eq_zero_iff.mpr fun m hm => by
              obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hm
              have hnl := Bool.eq_false_iff.mpr fun hc => hdisj ⟨r, .inl ⟨w, hw, hc⟩⟩
              have := Val.badBorrowShrResTy_le_countBorrowShrRes ℓ τ₀ w
              have := (val_counts_zero_of_containsLoan_false hnl).2.2.2; omega
        rw [hsum_A, hz_ite_0 _ (by simp [Val.badBorrowShrResTy, EqUpToRegions.refl]), hA0]
      · refine ⟨τ_e_in, ?_⟩
        rw [hsum_A, hz_ite_0 _ (by simp [Val.badBorrowShrResTy, beq_false_of_ne hℓ]), hbb_in]
  | @«mut» ρ₀ τ₀ ℓ₀ _ _ =>
    have hz_ite : ∀ (f : Val → Nat), f (.borrowMut ℓ₀ (.ignored τ₀)) = 0 →
        (regions.map (fun r => listSumCnt f ((if r == ρ₀ then ([.borrowMut ℓ₀ (.ignored τ₀)], ([] : List AbsProj)) else ([], [])).1))).sum = 0 :=
      fun f hf => list_sum_eq_zero_iff.mpr fun n hn => by
        obtain ⟨r, _, rfl⟩ := List.mem_map.mp hn; by_cases hr : r == ρ₀ <;> simp [hr, listSumCnt, hf]
    refine ⟨fun r w hw => by by_cases hr : r == ρ₀ <;> simp_all [Val.noStackedLoanShr, Val.badLoanShrClean],
      fun _ => hz_ite _ rfl, fun ℓ => ⟨hz_ite _ rfl, hz_ite _ rfl, ?_, .unit, hz_ite _ rfl⟩⟩
    have hle : ∀ r, listSumCnt (Val.countBorrowMut ℓ) ((if r == ρ₀ then ([.borrowMut ℓ₀ (.ignored τ₀)], ([] : List AbsProj)) else ([], [])).1) =
        if r == ρ₀ then (if ℓ == ℓ₀ then 1 else 0) else 0 := by
      intro r; by_cases hr : r == ρ₀ <;> simp [hr, listSumCnt, Val.countBorrowMut]
    simp only [hle]
    exact sum_regions_nodup_ite hnd ρ₀ _ (by by_cases hl : ℓ == ℓ₀ <;> simp [hl])
  | @pair τ₀ τ₁ A₀ A₁ _ _ hdisj _ ih₀ ih₁ =>
    obtain ⟨hAw₀, hsym₀, hl₀⟩ := ih₀
    obtain ⟨hAw₁, hsym₁, hl₁⟩ := ih₁
    have hsum_A : ∀ f : Val → Nat,
        (regions.map (fun r => listSumCnt f ((A₀ r).1 ++ (A₁ r).1))).sum =
        (regions.map (fun r => listSumCnt f (A₀ r).1)).sum +
        (regions.map (fun r => listSumCnt f (A₁ r).1)).sum :=
      fun f => by simp only [fun r => listSumCnt_append f (A₀ r).1 (A₁ r).1, list_sum_add]
    refine ⟨fun r w hw => (List.mem_append.mp hw).elim (hAw₀ r w) (hAw₁ r w),
      fun σ => by rw [hsum_A, hsym₀ σ, hsym₁ σ], fun ℓ => ?_⟩
    obtain ⟨hlm₀, hls₀, hbm₀, τ₀_e, hbb₀⟩ := hl₀ ℓ
    obtain ⟨hlm₁, hls₁, hbm₁, τ₁_e, hbb₁⟩ := hl₁ ℓ
    have hz_abs : ∀ {A : RegionVar → List Val × List AbsProj}, ¬ AbsMap.containsLoan A ℓ →
        ∀ (f : Val → Nat), (∀ w, w.containsLoan ℓ = Bool.false → f w = 0) →
        (regions.map (fun r => listSumCnt f (A r).1)).sum = 0 := fun hnot f hf =>
      list_sum_eq_zero_iff.mpr fun n hn => by
        obtain ⟨r, _, rfl⟩ := List.mem_map.mp hn
        exact list_sum_eq_zero_iff.mpr fun m hm => by
          obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hm
          exact hf w (Bool.eq_false_iff.mpr fun hc => hnot ⟨r, .inl ⟨w, hw, hc⟩⟩)
    have hz_bm : ∀ w : Val, w.containsLoan ℓ = Bool.false → w.countBorrowMut ℓ = 0 :=
      fun _ hw => (val_counts_zero_of_containsLoan_false hw).2.2.1
    have hz_bb : ∀ τ_r (w : Val), w.containsLoan ℓ = Bool.false → w.badBorrowShrResTy ℓ τ_r = 0 := fun τ_r w hw => by
      have := Val.badBorrowShrResTy_le_countBorrowShrRes ℓ τ_r w
      have := (val_counts_zero_of_containsLoan_false hw).2.2.2; omega
    by_cases hc₀ : AbsMap.containsLoan A₀ ℓ
    · have hA₁_nl := hdisj ℓ hc₀
      exact ⟨by rw [hsum_A, hlm₀, hlm₁], by rw [hsum_A, hls₀, hls₁],
        by rw [hsum_A, hz_abs hA₁_nl _ hz_bm]; omega, τ₀_e, by rw [hsum_A, hbb₀, hz_abs hA₁_nl _ (hz_bb τ₀_e)]⟩
    · exact ⟨by rw [hsum_A, hlm₀, hlm₁], by rw [hsum_A, hls₀, hls₁],
        by rw [hsum_A, hz_abs hc₀ _ hz_bm]; omega, τ₁_e, by rw [hsum_A, hz_abs hc₀ _ (hz_bb τ₁_e), hbb₁]⟩

private theorem initExternList_wf_counts {Ω : State} {τs : List Ty}
    {A : RegionVar → List Val × List AbsProj}
    (h : InitExternList Ω τs A) {regions : List RegionVar} (hnd : regions.Nodup) :
    (∀ r w, w ∈ (A r).1 → w.noStackedLoanShr = Bool.true ∧ w.badLoanShrClean = 0) ∧
    (∀ σ, (regions.map (fun r => listSumCnt (Val.countSym σ) (A r).1)).sum = 0) ∧
    (∀ ℓ, (regions.map (fun r => listSumCnt (Val.countLoanMut ℓ) (A r).1)).sum = 0 ∧
      (regions.map (fun r => listSumCnt (Val.countLoanShr ℓ) (A r).1)).sum = 0 ∧
      (regions.map (fun r => listSumCnt (Val.countBorrowMut ℓ) (A r).1)).sum ≤ 1 ∧
      ∃ τ_e, (regions.map (fun r => listSumCnt (Val.badBorrowShrResTy ℓ τ_e) (A r).1)).sum = 0) := by
  have list_sum_add : ∀ {α : Type} (xs : List α) (f g : α → Nat),
      (xs.map (fun x => f x + g x)).sum = (xs.map f).sum + (xs.map g).sum := by
    intro α xs f g; induction xs with
    | nil => rfl
    | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih]; omega
  induction h with
  | nil =>
    have hz0 : ∀ f : Val → Nat, (regions.map (fun _ => listSumCnt f ([] : List Val))).sum = 0 :=
      fun f => list_sum_eq_zero_iff.mpr fun n hn => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp hn; rfl
    exact ⟨by nofun, fun _ => hz0 _, fun _ => ⟨hz0 _, hz0 _, by rw [hz0]; omega, .unit, hz0 _⟩⟩
  | @cons τ₀ τs₀ A₀ A₁ h₀ _ hdisj _ ih₁ =>
    obtain ⟨hAw₀, hsym₀, hl₀⟩ := initExtern_wf_counts h₀ hnd
    obtain ⟨hAw₁, hsym₁, hl₁⟩ := ih₁
    have hsum_A : ∀ f : Val → Nat,
        (regions.map (fun r => listSumCnt f ((A₀ r).1 ++ (A₁ r).1))).sum =
        (regions.map (fun r => listSumCnt f (A₀ r).1)).sum +
        (regions.map (fun r => listSumCnt f (A₁ r).1)).sum :=
      fun f => by simp only [fun r => listSumCnt_append f (A₀ r).1 (A₁ r).1, list_sum_add]
    refine ⟨fun r w hw => (List.mem_append.mp hw).elim (hAw₀ r w) (hAw₁ r w),
      fun σ => by rw [hsum_A, hsym₀ σ, hsym₁ σ], fun ℓ => ?_⟩
    obtain ⟨hlm₀, hls₀, hbm₀, τ₀_e, hbb₀⟩ := hl₀ ℓ
    obtain ⟨hlm₁, hls₁, hbm₁, τ₁_e, hbb₁⟩ := hl₁ ℓ
    have hz_abs : ∀ {A : RegionVar → List Val × List AbsProj}, ¬ AbsMap.containsLoan A ℓ →
        ∀ (f : Val → Nat), (∀ w, w.containsLoan ℓ = Bool.false → f w = 0) →
        (regions.map (fun r => listSumCnt f (A r).1)).sum = 0 := fun hnot f hf =>
      list_sum_eq_zero_iff.mpr fun n hn => by
        obtain ⟨r, _, rfl⟩ := List.mem_map.mp hn
        exact list_sum_eq_zero_iff.mpr fun m hm => by
          obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hm
          exact hf w (Bool.eq_false_iff.mpr fun hc => hnot ⟨r, .inl ⟨w, hw, hc⟩⟩)
    have hz_bm : ∀ w : Val, w.containsLoan ℓ = Bool.false → w.countBorrowMut ℓ = 0 :=
      fun _ hw => (val_counts_zero_of_containsLoan_false hw).2.2.1
    have hz_bb : ∀ τ_r (w : Val), w.containsLoan ℓ = Bool.false → w.badBorrowShrResTy ℓ τ_r = 0 := fun τ_r w hw => by
      have := Val.badBorrowShrResTy_le_countBorrowShrRes ℓ τ_r w
      have := (val_counts_zero_of_containsLoan_false hw).2.2.2; omega
    by_cases hc₀ : AbsMap.containsLoan A₀ ℓ
    · have hA₁_nl := hdisj ℓ hc₀
      exact ⟨by rw [hsum_A, hlm₀, hlm₁], by rw [hsum_A, hls₀, hls₁],
        by rw [hsum_A, hz_abs hA₁_nl _ hz_bm]; omega, τ₀_e, by rw [hsum_A, hbb₀, hz_abs hA₁_nl _ (hz_bb τ₀_e)]⟩
    · exact ⟨by rw [hsum_A, hlm₀, hlm₁], by rw [hsum_A, hls₀, hls₁],
        by rw [hsum_A, hz_abs hc₀ _ hz_bm]; omega, τ₁_e, by rw [hsum_A, hz_abs hc₀ _ (hz_bb τ₁_e), hbb₁]⟩

private theorem zip_nodup_cnt_le {cnt : Val → Nat} {xs : List Var} {vs : List Val}
    (hnd : xs.Nodup) {x₁ x₂ : Var} {v₁ v₂ : Val}
    (hm₁ : (x₁, v₁) ∈ xs.zip vs) (hm₂ : (x₂, v₂) ∈ xs.zip vs) :
    cnt v₁ ≤ listSumCnt cnt vs ∧ (x₁ ≠ x₂ → cnt v₁ + cnt v₂ ≤ listSumCnt cnt vs) := by
  have mem_le : ∀ {ys : List Val} {v : Val}, v ∈ ys → cnt v ≤ listSumCnt cnt ys := by
    intro ys v hv; induction ys with
    | nil => cases hv
    | cons y ys ih =>
      change cnt v ≤ cnt y + listSumCnt cnt ys
      rcases List.mem_cons.mp hv with rfl | htl
      · omega
      · have := ih htl; omega
  refine ⟨mem_le (List.of_mem_zip hm₁).2, fun hne => ?_⟩
  induction xs generalizing vs with
  | nil => simp at hm₁
  | cons x xs ih =>
    cases vs with
    | nil => simp at hm₁
    | cons v vs =>
      obtain ⟨_, hnd_xs⟩ := List.nodup_cons.mp hnd
      simp only [List.zip_cons_cons, List.mem_cons, Prod.mk.injEq] at hm₁ hm₂
      change cnt v₁ + cnt v₂ ≤ cnt v + listSumCnt cnt vs
      rcases hm₁ with ⟨rfl, rfl⟩ | hm₁'
      · rcases hm₂ with ⟨rfl, _⟩ | hm₂'
        · exact absurd rfl hne
        · have := mem_le (List.of_mem_zip hm₂').2; omega
      · rcases hm₂ with ⟨rfl, rfl⟩ | hm₂'
        · have := mem_le (List.of_mem_zip hm₁').2; omega
        · have := ih hnd_xs hm₁' hm₂'; omega

theorem InitSym.env_lookup_cases {fd : FunDecl} {absIds : List AbsId}
    {A_ext : RegionVar → List Val × List AbsProj} {paramVals : List Val} {Ω₀ : State}
    (hinit : InitSym fd absIds A_ext paramVals Ω₀) {id : Ident} {v : Val}
    (hg : Ω₀ id = some v) :
    (∃ τ, v = .bot τ) ∨ ∃ x, id = .var x ∧ (x, v) ∈ (fd.params.map Prod.fst).zip paramVals := by
  cases id with
  | unnamed u => rw [InitSym.lookup?_unnamed_none hinit u] at hg; cases hg
  | var x =>
    by_cases hret : x = fd.retVar
    · subst hret; rw [InitSym.lookup?_retVar hinit] at hg; cases hg; exact .inl ⟨_, rfl⟩
    · by_cases hloc : x ∈ fd.locals.map Prod.fst
      · obtain ⟨⟨x', τ⟩, hm, rfl⟩ := List.mem_map.mp hloc
        rw [InitSym.bindBotVars_lookup? hinit hm] at hg; cases hg; exact .inl ⟨τ, rfl⟩
      · by_cases hpar : x ∈ fd.params.map Prod.fst
        · have hlen : (fd.params.map Prod.fst).length = paramVals.length := by
            rw [List.length_map, InitSym.params_length hinit]
          obtain ⟨idx, hidx, hx_eq⟩ := List.getElem_of_mem hpar
          have hidx_p : idx < fd.params.length := by simpa using hidx
          have hidx_v : idx < paramVals.length := hlen ▸ hidx
          have hzm : (x, paramVals[idx]) ∈ (fd.params.map Prod.fst).zip paramVals := by
            have hmem := List.getElem_mem (l := (fd.params.map Prod.fst).zip paramVals) (n := idx)
              (by simp [List.length_zip]; omega)
            simpa [List.getElem_zip, hx_eq] using hmem
          rw [InitSym.bindVars_lookup? hinit hzm] at hg; cases hg
          exact .inr ⟨x, rfl, hzm⟩
        · rw [InitSym.lookup?_other hinit hret hpar hloc] at hg; cases hg

theorem zip_map_snd_eq {α β γ : Type} {xs : List α} {ys : List β}
    (hlen : xs.length = ys.length) (g : β → γ) :
    (xs.zip ys).map (fun p => g p.2) = ys.map g := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp at hlen ⊢
  | cons x xs ih =>
    cases ys with
    | nil => simp at hlen
    | cons y ys =>
      simp only [List.zip_cons_cons, List.map_cons]
      exact congrArg (g y :: ·) (ih (Nat.succ.inj hlen))

private theorem InitSym.amo_and_zero_helpers {fd : FunDecl} {absIds : List AbsId}
    {A_ext : RegionVar → List Val × List AbsProj} {paramVals : List Val} {Ω₀ : State}
    (hinit : InitSym fd absIds A_ext paramVals Ω₀) :
    (∀ cnt : Val → Nat, (∀ τ, cnt (.bot τ) = 0) →
      listSumCnt cnt paramVals + absSumCnt cnt Ω₀.abs ≤ 1 → AtMostOneOf cnt Ω₀) ∧
    (∀ cnt : Val → Nat, (∀ τ, cnt (.bot τ) = 0) →
      listSumCnt cnt paramVals = 0 → absSumCnt cnt Ω₀.abs = 0 → IsZeroOf cnt Ω₀) := by
  have hnd_p : (fd.params.map Prod.fst).Nodup := by
    have hnd := InitSym.nodup_vars hinit
    simp only [List.nodup_cons, List.nodup_append] at hnd; exact hnd.2.1
  refine ⟨fun cnt hbot hsum => ⟨?_, ?_, by omega, ?_⟩, fun cnt hbot hvp habs => ⟨?_, habs⟩⟩
  · intro id v hg
    rcases InitSym.env_lookup_cases hinit hg with ⟨τ, rfl⟩ | ⟨x, _, hm⟩
    · rw [hbot]; omega
    · have := (zip_nodup_cnt_le (cnt := cnt) hnd_p hm hm).1; omega
  · intro id₁ id₂ v₁ v₂ hne h₁ h₂ hp₁
    rcases InitSym.env_lookup_cases hinit h₁ with ⟨τ, rfl⟩ | ⟨x₁, rfl, hm₁⟩
    · rw [hbot] at hp₁; omega
    · rcases InitSym.env_lookup_cases hinit h₂ with ⟨τ, rfl⟩ | ⟨x₂, rfl, hm₂⟩
      · exact hbot τ
      · have := (zip_nodup_cnt_le (cnt := cnt) hnd_p hm₁ hm₂).2 (fun h => hne (congrArg Ident.var h))
        omega
  · rintro ⟨⟨id, v, hg, hp⟩, ha⟩
    rcases InitSym.env_lookup_cases hinit hg with ⟨τ, rfl⟩ | ⟨x, _, hm⟩
    · rw [hbot] at hp; omega
    · have := (zip_nodup_cnt_le (cnt := cnt) hnd_p hm hm).1; omega
  · intro id v hg
    rcases InitSym.env_lookup_cases hinit hg with ⟨τ, rfl⟩ | ⟨x, _, hm⟩
    · exact hbot τ
    · have := (zip_nodup_cnt_le (cnt := cnt) hnd_p hm hm).1; omega

private theorem absSumCnt_append (cnt : Val → Nat) (xs ys : List RegionAbs) :
    absSumCnt cnt (xs ++ ys) = absSumCnt cnt xs + absSumCnt cnt ys := by
  unfold absSumCnt
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.cons_append, List.map_cons, List.sum_cons]
    have h1 : (List.map (fun A => listSumCnt cnt A.vals) (xs ++ ys)).sum =
        (List.map (fun A => listSumCnt cnt A.vals) xs).sum +
        (List.map (fun A => listSumCnt cnt A.vals) ys).sum := ih
    omega

private theorem absSumCnt_mkStaticOutAbs (cnt : Val → Nat) (staticId : AbsId) (ws : List Val) :
    absSumCnt cnt (mkStaticOutAbs staticId ws) = listSumCnt cnt ws := by
  dsimp only [mkStaticOutAbs]
  cases h : ws.isEmpty
  · simp [absSumCnt, listSumCnt]
  · have hnil : ws = [] := List.isEmpty_iff.mp h
    subst hnil
    rfl

theorem InitSym.partialWF_and_loanShr {fd : FunDecl} {absIds : List AbsId}
    {A_ext : RegionVar → List Val × List AbsProj} {paramVals : List Val} {Ω₀ : State}
    (hinit : InitSym fd absIds A_ext paramVals Ω₀)
    (hnested : fd.nestedInnerRegions = []) :
    PartialStateWF Ω₀ ∧ Ω₀.UniqueLoanShr ∧ Ω₀.LoanShrClean := by
  obtain ⟨amo, zero⟩ := InitSym.amo_and_zero_helpers hinit
  cases hinit with
  | mkNested hne => exact absurd hnested hne
  | mk hlenAbs hnodupAbs hext hparams hdisjExtParams hdisjExtParamsSym hA_in hnodupVars hnodupRegions hnested' hself houtlives hstaticDisj hnoStaticReg hparamShape =>
    rename_i A_out_params A_in staticId
    have h_init : InitSym fd absIds A_ext paramVals (fd.initSymState paramVals A_in) :=
      .mk hlenAbs hnodupAbs hext hparams hdisjExtParams hdisjExtParamsSym hA_in hnodupVars hnodupRegions hnested' hself houtlives hstaticDisj hnoStaticReg hparamShape
    have hnd_all : (staticRegion :: fd.regions).Nodup :=
      List.nodup_cons.mpr ⟨(fun hm => by rw [List.contains_iff_mem.mpr hm] at hnoStaticReg; cases hnoStaticReg),
        hnodupRegions⟩
    obtain ⟨⟨hv_all, hAp_w, hz_p⟩, hsym_p, hl_p⟩ := projOutputList_wf_counts hparams hnd_all
    obtain ⟨hAe_w, hsym_e, hl_e⟩ := initExternList_wf_counts hext hnodupRegions
    have list_sum_add : ∀ {α : Type} (xs : List α) (f g : α → Nat),
        (xs.map (fun x => f x + g x)).sum = (xs.map f).sum + (xs.map g).sum := by
      intro α xs f g; induction xs with
      | nil => rfl
      | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih]; omega
    have habs_cnt : ∀ cnt : Val → Nat,
        absSumCnt cnt (fd.initSymState paramVals A_in).abs =
        (fd.regions.map (fun r => listSumCnt cnt (A_ext r).1)).sum +
        ((staticRegion :: fd.regions).map (fun r => listSumCnt cnt (A_out_params r).1)).sum := by
      intro cnt
      rw [FunDecl.initSymState_abs, hA_in, absSumCnt_append, absSumCnt_mkStaticOutAbs]
      have hmain : absSumCnt cnt ((absIds.zip fd.regions).map fun (id, ρ) =>
          RegionAbs.mk id [ρ] ((A_ext ρ).1 ++ (A_out_params ρ).1) ((A_ext ρ).2 ++ (A_out_params ρ).2) [] [] (!fd.isPureShrCallee)) =
          (fd.regions.map (fun r => listSumCnt cnt (A_ext r).1)).sum +
          (fd.regions.map (fun r => listSumCnt cnt (A_out_params r).1)).sum := by
        unfold absSumCnt
        rw [List.map_map]
        have hfn : ((fun A : RegionAbs => listSumCnt cnt A.vals) ∘
            fun (id, ρ) => RegionAbs.mk id [ρ] ((A_ext ρ).1 ++ (A_out_params ρ).1) ((A_ext ρ).2 ++ (A_out_params ρ).2) [] [] (!fd.isPureShrCallee)) =
            (fun p : AbsId × RegionVar => listSumCnt cnt (A_ext p.2).1 + listSumCnt cnt (A_out_params p.2).1) :=
          funext fun (_, r) => listSumCnt_append cnt (A_ext r).1 (A_out_params r).1
        rw [hfn, zip_map_snd_eq hlenAbs (fun r => listSumCnt cnt (A_ext r).1 + listSumCnt cnt (A_out_params r).1),
          list_sum_add]
      rw [hmain, List.map_cons, List.sum_cons]
      omega
    have hz_abs_rs : ∀ (rs : List RegionVar) {A : RegionVar → List Val × List AbsProj} {ℓ : Loan}, ¬ AbsMap.containsLoan A ℓ →
        ∀ (f : Val → Nat), (∀ w, w.containsLoan ℓ = Bool.false → f w = 0) →
        (rs.map (fun r => listSumCnt f (A r).1)).sum = 0 := fun rs {_ _} hnot f hf =>
      list_sum_eq_zero_iff.mpr fun n hn => by
        obtain ⟨r, _, rfl⟩ := List.mem_map.mp hn
        exact list_sum_eq_zero_iff.mpr fun m hm => by
          obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hm
          exact hf w (Bool.eq_false_iff.mpr fun hc => hnot ⟨r, .inl ⟨w, hw, hc⟩⟩)
    have hz_vs : ∀ {ℓ : Loan}, (paramVals.any (fun v => v.containsLoan ℓ)) = Bool.false →
        ∀ (f : Val → Nat), (∀ w, w.containsLoan ℓ = Bool.false → f w = 0) → listSumCnt f paramVals = 0 :=
      fun hnot f hf => list_sum_eq_zero_iff.mpr fun n hn => by
        obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hn
        exact hf w (Bool.eq_false_iff.mpr fun hc => by have h := List.any_eq_false.mp hnot w hw; simp [hc] at h)
    have hall : (fd.initSymState paramVals A_in).AllUniqueAbs := by
      unfold State.AllUniqueAbs
      rw [FunDecl.initSymState_abs, hA_in, List.map_append, List.map_map]
      have hfst : ∀ {xs : List AbsId} {ys : List RegionVar}, xs.length = ys.length →
          (xs.zip ys).map (RegionAbs.absId ∘ fun (id, ρ) =>
            RegionAbs.mk id [ρ] ((A_ext ρ).1 ++ (A_out_params ρ).1) ((A_ext ρ).2 ++ (A_out_params ρ).2) [] [] (!fd.isPureShrCallee)) = xs := by
        intro xs ys hl; induction xs generalizing ys with
        | nil => simp
        | cons x xs ih =>
          cases ys with
          | nil => simp at hl
          | cons y ys => simp only [List.zip_cons_cons, List.map_cons]; exact congrArg (x :: ·) (ih (Nat.succ.inj hl))
      rw [hfst hlenAbs, List.nodup_append]
      refine ⟨hnodupAbs, mkStaticOutAbs_absId_nodup _ _, ?_⟩
      intro a ha b hb heq
      rcases List.mem_map.mp hb with ⟨B, hB, rfl⟩
      rw [(mem_mkStaticOutAbs_absId hB).1] at heq
      exact hstaticDisj (heq ▸ ha)
    refine ⟨⟨hall, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
    · -- NoMixedLoans
      intro ℓ hshr
      have ls_pos_of_true : ∀ u : Val, u.containsLoanShr ℓ = Bool.true → 1 ≤ u.countLoanShr ℓ := by
        intro u hu; induction u with
        | lit _ | rawPtr _ _ _ | sym _ _ | symB _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | ignored _ =>
          simp [Val.containsLoanShr] at hu
        | left _ _ ih | right _ _ ih | borrowMut _ _ ih =>
          simpa [Val.containsLoanShr, Val.countLoanShr] using ih hu
        | pair _ _ ih₀ ih₁ =>
          simp only [Val.containsLoanShr, Val.countLoanShr, Bool.or_eq_true] at hu ⊢
          rcases hu with h | h
          · have := ih₀ h; omega
          · have := ih₁ h; omega
        | loanShr ℓ' u ih =>
          simp only [Val.containsLoanShr, Val.countLoanShr, Bool.or_eq_true] at hu ⊢
          rcases hu with h | h
          · simp [h]
          · have := ih h; omega
      have hpos : 1 ≤ ((staticRegion :: fd.regions).map (fun r => listSumCnt (Val.countLoanShr ℓ) (A_out_params r).1)).sum := by
        have h1 : 1 ≤ listSumCnt (Val.countLoanShr ℓ) paramVals +
            absSumCnt (Val.countLoanShr ℓ) (fd.initSymState paramVals A_in).abs := by
          rcases hshr with ⟨id, v, hg, hc⟩ | ⟨A, hA, hc⟩
          · rcases InitSym.env_lookup_cases h_init hg with ⟨τ, rfl⟩ | ⟨_, _, hm⟩
            · simp [Val.containsLoanShr] at hc
            · have hle : v.countLoanShr ℓ ≤ listSumCnt (Val.countLoanShr ℓ) paramVals :=
                (zip_nodup_cnt_le (by have h := InitSym.nodup_vars h_init; simp only [List.nodup_cons, List.nodup_append] at h; exact h.2.1) hm hm).1
              have hvp := ls_pos_of_true v hc
              omega
          · obtain ⟨w, hw, hwc⟩ := List.any_eq_true.mp hc
            have hwp := ls_pos_of_true w hwc
            have mem_sum_le : ∀ (f : Val → Nat) {ys : List Val} {z : Val}, z ∈ ys → f z ≤ listSumCnt f ys := by
              intro f ys z hm; induction ys with
              | nil => cases hm
              | cons y ys ih =>
                change f z ≤ f y + listSumCnt f ys
                rcases List.mem_cons.mp hm with rfl | htl
                · omega
                · have := ih htl; omega
            have abs_sum_le : ∀ (f : Val → Nat) {As : List RegionAbs} {B : RegionAbs}, B ∈ As →
                listSumCnt f B.vals ≤ absSumCnt f As := by
              intro f As B hm; induction As with
              | nil => cases hm
              | cons C As ih =>
                change listSumCnt f B.vals ≤ listSumCnt f C.vals + absSumCnt f As
                rcases List.mem_cons.mp hm with rfl | htl
                · omega
                · have := ih htl; omega
            have hAp : 1 ≤ listSumCnt (Val.countLoanShr ℓ) A.vals := by
              have := mem_sum_le (Val.countLoanShr ℓ) hw; omega
            have habsp : 1 ≤ absSumCnt (Val.countLoanShr ℓ) (fd.initSymState paramVals A_in).abs := by
              have := abs_sum_le (Val.countLoanShr ℓ) hA; omega
            omega
        rw [(hz_p ℓ).1, habs_cnt, (hl_e ℓ).2.1] at h1; omega
      have hne_ext : ¬ AbsMap.containsLoan A_ext ℓ := fun hc_ext => by
        have h0 := hz_abs_rs (staticRegion :: fd.regions) (hdisjExtParams ℓ hc_ext).2 (Val.countLoanShr ℓ)
          (fun _ hw => (val_counts_zero_of_containsLoan_false hw).2.1)
        omega
      obtain ⟨hlm_z, hbm_z⟩ := (hl_p ℓ).2.2.2.1 hpos
      have hbe_z := hz_abs_rs fd.regions hne_ext (Val.countBorrowMut ℓ) (fun _ hw => (val_counts_zero_of_containsLoan_false hw).2.2.1)
      have hz_lm_all : IsZeroOf (Val.countLoanMut ℓ) (fd.initSymState paramVals A_in) :=
        zero _ (fun _ => rfl) (hz_p ℓ).2.1 (by rw [habs_cnt, (hl_e ℓ).1, hlm_z])
      have hz_bm_all : IsZeroOf (Val.countBorrowMut ℓ) (fd.initSymState paramVals A_in) :=
        zero _ (fun _ => rfl) hbm_z (by rw [habs_cnt, hbe_z, (hz_p ℓ).2.2])
      have abs_sum_le' : ∀ (f : Val → Nat) {As : List RegionAbs} {B : RegionAbs}, B ∈ As →
          listSumCnt f B.vals ≤ absSumCnt f As := by
        intro f As B hm; induction As with
        | nil => cases hm
        | cons C As ih =>
          change listSumCnt f B.vals ≤ listSumCnt f C.vals + absSumCnt f As
          rcases List.mem_cons.mp hm with rfl | htl
          · omega
          · have := ih htl; omega
      refine ⟨?_, ?_⟩
      · rintro (⟨id, v, hg, hc⟩ | ⟨A, hA, hc⟩)
        · have hp := Val.containsLoanMut_iff_countLoanMut_pos.mp hc; have := hz_lm_all.1 id v hg; omega
        · have hp := RegionAbs.containsLoanMut_iff_countLoanMut_pos.mp hc
          have hle : A.countLoanMut ℓ ≤ absSumCnt (Val.countLoanMut ℓ) (fd.initSymState paramVals A_in).abs :=
            abs_sum_le' (Val.countLoanMut ℓ) hA
          have := hz_lm_all.2; omega
      · rintro (⟨id, v, hg, hc⟩ | ⟨A, hA, hc⟩)
        · have hp := Val.containsBorrowMut_iff_countBorrowMut_pos.mp hc; have := hz_bm_all.1 id v hg; omega
        · obtain ⟨w, hw, hwc⟩ := List.any_eq_true.mp hc
          have hp := Val.containsBorrowMut_iff_countBorrowMut_pos.mp hwc
          have h1 : w.countBorrowMut ℓ ≤ listSumCnt (Val.countBorrowMut ℓ) A.vals := by
            have mem_le : ∀ {ys : List Val}, w ∈ ys → w.countBorrowMut ℓ ≤ listSumCnt (Val.countBorrowMut ℓ) ys := by
              intro ys hm; induction ys with
              | nil => cases hm
              | cons y ys ih =>
                change _ ≤ Val.countBorrowMut ℓ y + listSumCnt _ ys
                rcases List.mem_cons.mp hm with rfl | htl
                · omega
                · have := ih htl; omega
            exact mem_le hw
          have h2 := abs_sum_le' (Val.countBorrowMut ℓ) hA
          have := hz_bm_all.2; omega
    · -- UniqueSym
      intro σ; rw [atMostOneSym_iff]
      exact amo _ (fun _ => rfl) (by rw [habs_cnt, hsym_e σ]; have := hsym_p σ; omega)
    · -- UniqueLoanMut
      intro ℓ; rw [atMostOneLoanMut_iff]
      exact amo _ (fun _ => rfl) (by rw [(hz_p ℓ).2.1, habs_cnt, (hl_e ℓ).1]; have := (hl_p ℓ).1; omega)
    · -- UniqueBorrowMut
      intro ℓ; rw [atMostOneBorrowMut_iff]
      refine amo _ (fun _ => rfl) ?_
      rw [habs_cnt, (hz_p ℓ).2.2, Nat.add_zero]
      by_cases hc_e : AbsMap.containsLoan A_ext ℓ
      · rw [hz_vs (hdisjExtParams ℓ hc_e).1 _ (fun _ hw => (val_counts_zero_of_containsLoan_false hw).2.2.1), Nat.zero_add]
        exact (hl_e ℓ).2.2.1
      · rw [hz_abs_rs fd.regions hc_e _ (fun _ hw => (val_counts_zero_of_containsLoan_false hw).2.2.1), Nat.add_zero]
        exact (hl_p ℓ).2.2.1
    · -- NoStackedLoanShr
      refine ⟨fun id v hg => ?_, fun A hA w hw => ?_⟩
      · rcases InitSym.env_lookup_cases h_init hg with ⟨_, rfl⟩ | ⟨_, _, hm⟩
        · rfl
        · exact (hv_all v (List.of_mem_zip hm).2).1
      · rw [FunDecl.initSymState_abs, hA_in] at hA
        rcases List.mem_append.mp hA with hA | hA
        · obtain ⟨⟨_, r⟩, _, rfl⟩ := List.mem_map.mp hA
          exact (List.mem_append.mp hw).elim (fun h => (hAe_w r w h).1) (fun h => (hAp_w r w h).1)
        · rw [(mem_mkStaticOutAbs_absId hA).2.2.1] at hw
          exact (hAp_w staticRegion w hw).1
    · -- EnvIsEnvVal
      intro id v hg
      rcases InitSym.env_lookup_cases h_init hg with ⟨_, rfl⟩ | ⟨_, _, hm⟩
      · rfl
      · exact (hv_all v (List.of_mem_zip hm).2).2.1
    · -- SharedLoansTyped
      intro ℓ
      obtain ⟨_, _, _, _, τ_c, hbb_p, hbbA_p, hbl_p⟩ := hl_p ℓ
      obtain ⟨hlm_e, hls_e, _, τ_e, hbb_e⟩ := hl_e ℓ
      have hbl_e_any : ∀ τ_r, (fd.regions.map (fun r => listSumCnt (Val.badLoanShrTy ℓ τ_r) (A_ext r).1)).sum = 0 := by
        intro τ_r; refine list_sum_eq_zero_iff.mpr fun n hn => ?_
        obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hn
        refine list_sum_eq_zero_iff.mpr fun m hm => ?_
        obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hm
        have hle := Val.badLoanShrTy_le_countLoanShr ℓ τ_r w
        have hrz : listSumCnt (Val.countLoanShr ℓ) (A_ext r).1 = 0 :=
          list_sum_eq_zero_iff.mp hls_e _ (List.mem_map_of_mem hr)
        have hwz : w.countLoanShr ℓ = 0 := list_sum_eq_zero_iff.mp hrz _ (List.mem_map_of_mem hw)
        omega
      have hbl_v_any : ∀ τ_r, listSumCnt (Val.badLoanShrTy ℓ τ_r) paramVals = 0 := by
        intro τ_r; refine list_sum_eq_zero_iff.mpr fun n hn => ?_
        obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hn
        have hle := Val.badLoanShrTy_le_countLoanShr ℓ τ_r w
        have hwz : w.countLoanShr ℓ = 0 := list_sum_eq_zero_iff.mp (hz_p ℓ).1 _ (List.mem_map_of_mem hw)
        omega
      by_cases hc_e : AbsMap.containsLoan A_ext ℓ
      · obtain ⟨hvs_nl, hAp_nl⟩ := hdisjExtParams ℓ hc_e
        refine ⟨τ_e, zero _ (fun _ => rfl) (hbl_v_any τ_e) ?_, zero _ (fun _ => rfl) ?_ ?_⟩
        · rw [habs_cnt, hbl_e_any τ_e, hz_abs_rs (staticRegion :: fd.regions) hAp_nl _ (fun w hw => by
            have := Val.badLoanShrTy_le_countLoanShr ℓ τ_e w
            have := (val_counts_zero_of_containsLoan_false hw).2.1; omega)]
        · exact hz_vs hvs_nl _ (fun w hw => by
            have := Val.badBorrowShrResTy_le_countBorrowShrRes ℓ τ_e w
            have := (val_counts_zero_of_containsLoan_false hw).2.2.2; omega)
        · rw [habs_cnt, hbb_e, hz_abs_rs (staticRegion :: fd.regions) hAp_nl _ (fun w hw => by
            have := Val.badBorrowShrResTy_le_countBorrowShrRes ℓ τ_e w
            have := (val_counts_zero_of_containsLoan_false hw).2.2.2; omega)]
      · refine ⟨τ_c, zero _ (fun _ => rfl) (hbl_v_any τ_c) (by rw [habs_cnt, hbl_e_any τ_c, hbl_p]),
          zero _ (fun _ => rfl) hbb_p ?_⟩
        rw [habs_cnt, hz_abs_rs fd.regions hc_e _ (fun w hw => by
          have := Val.badBorrowShrResTy_le_countBorrowShrRes ℓ τ_c w
          have := (val_counts_zero_of_containsLoan_false hw).2.2.2; omega), hbbA_p]
    · -- UniqueLoanShr
      intro ℓ
      exact amo _ (fun _ => rfl) (by rw [(hz_p ℓ).1, habs_cnt, (hl_e ℓ).2.1]; have := (hl_p ℓ).2.1; omega)
    · -- LoanShrClean
      refine zero _ (fun _ => rfl) ?_ ?_
      · exact list_sum_eq_zero_iff.mpr fun n hn => by
          obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hn; exact (hv_all w hw).2.2
      · rw [habs_cnt]
        have h1 : (fd.regions.map (fun r => listSumCnt Val.badLoanShrClean (A_ext r).1)).sum = 0 :=
          list_sum_eq_zero_iff.mpr fun n hn => by
            obtain ⟨r, _, rfl⟩ := List.mem_map.mp hn
            exact list_sum_eq_zero_iff.mpr fun m hm => by
              obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hm; exact (hAe_w r w hw).2
        have h2 : ((staticRegion :: fd.regions).map (fun r => listSumCnt Val.badLoanShrClean (A_out_params r).1)).sum = 0 :=
          list_sum_eq_zero_iff.mpr fun n hn => by
            obtain ⟨r, _, rfl⟩ := List.mem_map.mp hn
            exact list_sum_eq_zero_iff.mpr fun m hm => by
              obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hm; exact (hAp_w r w hw).2
        rw [h1, h2]

private theorem adtSpec_mem_allRegions_of_containsRegion {r : RegionVar} :
    ∀ {s : LLBC.AdtSpec}, s.containsRegion r = Bool.true → r ∈ s.allRegions := by
  let P1 : LLBC.TyList → Prop := fun τs => τs.containsRegion r = Bool.true → r ∈ τs.allRegions
  let P2 : LLBC.AdtSpec → Prop := fun s => s.containsRegion r = Bool.true → r ∈ s.allRegions
  let P3 : LLBC.Ty → Prop := fun t => t.containsRegion r = Bool.true → r ∈ t.allRegions
  exact @LLBC.AdtSpec.rec P1 P2 P3
    (fun h => by simp [LLBC.TyList.containsRegion] at h)
    (fun _ _ ih₀ ih₁ h => by
      simp only [LLBC.TyList.containsRegion, Bool.or_eq_true] at h
      exact List.mem_append.mpr (h.imp ih₀ ih₁))
    (fun _ _ _ _ _ rs _ ih h => by
      simp only [LLBC.AdtSpec.containsRegion_eq, Bool.or_eq_true, List.contains_eq_mem,
        decide_eq_true_eq] at h
      simp only [LLBC.AdtSpec.allRegions_eq, List.mem_append]
      exact h.imp id ih)
    (fun h => by simp [LLBC.Ty.containsRegion] at h)
    (fun h => by simp [LLBC.Ty.containsRegion] at h)
    (fun h => by simp [LLBC.Ty.containsRegion] at h)
    (fun _ _ ih₀ ih₁ h => by
      simp only [LLBC.Ty.containsRegion, Bool.or_eq_true] at h
      exact List.mem_append.mpr (h.imp ih₀ ih₁))
    (fun _ _ ih₀ ih₁ h => by
      simp only [LLBC.Ty.containsRegion, Bool.or_eq_true] at h
      exact List.mem_append.mpr (h.imp ih₀ ih₁))
    (fun ρ _ ih h => by
      simp only [LLBC.Ty.containsRegion, Bool.or_eq_true, beq_iff_eq] at h
      exact h.elim (fun heq => heq ▸ .head _) (fun h' => .tail _ (ih h')))
    (fun ρ _ ih h => by
      simp only [LLBC.Ty.containsRegion, Bool.or_eq_true, beq_iff_eq] at h
      exact h.elim (fun heq => heq ▸ .head _) (fun h' => .tail _ (ih h')))
    (fun _ _ h => by simp [LLBC.Ty.containsRegion] at h)
    (fun _ ih h => ih h)
    (fun _ ih h => ih h)

theorem Ty.mem_allRegions_of_containsRegion {r : RegionVar} :
    ∀ {τ : Ty}, τ.containsRegion r = Bool.true → r ∈ τ.allRegions := by
  intro τ
  induction τ with
  | bool | int | unit | rawPtr _ => intro h; simp [Ty.containsRegion] at h
  | pair _ _ ih₀ ih₁ | sum _ _ ih₀ ih₁ =>
    intro h; simp only [Ty.containsRegion, Bool.or_eq_true] at h
    exact List.mem_append.mpr (h.imp ih₀ ih₁)
  | ref ρ _ ih | refMut ρ _ ih =>
    intro h; simp only [Ty.containsRegion, Bool.or_eq_true, beq_iff_eq] at h
    exact h.elim (fun heq => heq ▸ .head _) (fun h' => .tail _ (ih h'))
  | unsafeCell _ ih => exact ih
  | adt s => exact adtSpec_mem_allRegions_of_containsRegion

private theorem initExtern_projBorrows_mem_nonStaticRegions {Ω : State} {τ : Ty}
    {A_ext : RegionVar → List Val × List AbsProj}
    (hext : InitExtern Ω τ A_ext) (hshape : τ.staticShapeOk = Bool.true)
    {r : RegionVar} {σ : SymId} {τ' : Ty} {R : List RegionVar}
    (hp : AbsProj.projBorrows σ τ' R ∈ (A_ext r).2) : r ∈ τ.nonStaticRegions := by
  induction hext with
  | symbolic _ => cases hp
  | shared _ _ | sharedOpaque _ _ _ _ _ | «mut» _ _ =>
    dsimp only at hp; split at hp <;> cases hp
  | @sharedUnfold ρ τ₀ _ _ hbor _ _ _ _ ih =>
    have hs := Ty.ref_hasBorrows_staticShapeOk hbor (Or.inl hshape)
    have hr_in : r ∈ τ₀.nonStaticRegions := ih hs.2.2 hp
    simp only [Ty.nonStaticRegions, Ty.allRegions, List.mem_filter] at hr_in ⊢
    exact ⟨.tail _ hr_in.1, hr_in.2⟩
  | @symProj τ₀ _ _ _ _ hhead _ =>
    dsimp only at hp
    cases hcr : τ₀.containsRegion r <;>
      simp only [hcr, Bool.false_eq_true, ↓reduceIte, List.mem_singleton, List.not_mem_nil] at hp
    have hns := Ty.containsRegion_static_false_of_isSymProjHead hhead hshape
    have hne : r != staticRegion := bne_iff_ne.mpr fun heq => by rw [heq, hns] at hcr; cases hcr
    exact List.mem_filter.mpr ⟨Ty.mem_allRegions_of_containsRegion hcr, hne⟩
  | pair _ _ _ _ ih₀ ih₁ =>
    simp only [Ty.staticShapeOk, Bool.and_eq_true] at hshape
    simp only [Ty.nonStaticRegions, Ty.allRegions, List.filter_append, List.mem_append]
    exact (List.mem_append.mp hp).imp (ih₀ hshape.1) (ih₁ hshape.2)

private theorem initExternList_projBorrows_mem_nonStaticRegions {Ω : State} {τs : List Ty}
    {A_ext : RegionVar → List Val × List AbsProj}
    (hext : InitExternList Ω τs A_ext) (hshape : τs.all Ty.staticShapeOk = Bool.true)
    {r : RegionVar} {σ : SymId} {τ' : Ty} {R : List RegionVar}
    (hp : AbsProj.projBorrows σ τ' R ∈ (A_ext r).2) : ∃ τ ∈ τs, r ∈ τ.nonStaticRegions := by
  induction hext with
  | nil => cases hp
  | cons h₀ _ _ _ ih =>
    simp only [List.all_cons, Bool.and_eq_true] at hshape
    rcases List.mem_append.mp hp with hp₀ | hp₁
    · exact ⟨_, .head _, initExtern_projBorrows_mem_nonStaticRegions h₀ hshape.1 hp₀⟩
    · obtain ⟨τ, hτ, hr⟩ := ih hshape.2 hp₁; exact ⟨τ, .tail _ hτ, hr⟩

private theorem valContainsSymBWithTy_implies_any {v : Val} {σ : SymId} {τ : Ty}
    (h : valContainsSymBWithTy v σ τ = Bool.true) : valContainsAnySymWithTy v σ τ = Bool.true := by
  induction v with
  | symB _ _ => exact h
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | ignored _ =>
    simp [valContainsSymBWithTy] at h
  | left _ _ ih | right _ _ ih | borrowMut _ _ ih | loanShr _ _ ih =>
    simpa [valContainsSymBWithTy, valContainsAnySymWithTy] using ih h
  | pair _ _ ih₀ ih₁ =>
    simp only [valContainsSymBWithTy, valContainsAnySymWithTy, Bool.or_eq_true] at h ⊢
    exact h.imp ih₀ ih₁

private theorem valContainsSymBWithTy_unique_of_count_le_one {v : Val} {σ : SymId} {τ₁ τ₂ : Ty}
    (hle : v.countSym σ ≤ 1)
    (h₁ : valContainsSymBWithTy v σ τ₁ = Bool.true)
    (h₂ : valContainsSymBWithTy v σ τ₂ = Bool.true) : τ₁ = τ₂ := by
  have hpos : ∀ {u : Val} {τ : Ty}, valContainsSymBWithTy u σ τ = Bool.true → 1 ≤ u.countSym σ := by
    intro u τ hu
    exact Val.containsSym_iff_countSym_pos.mp
      (valContainsSym_of_valContainsAnySymWithTy (valContainsSymBWithTy_implies_any hu))
  induction v with
  | symB σ' τ' =>
    simp only [valContainsSymBWithTy, Bool.and_eq_true, beq_iff_eq] at h₁ h₂
    exact h₁.2.symm.trans h₂.2
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | ignored _ =>
    simp [valContainsSymBWithTy] at h₁
  | left _ _ ih | right _ _ ih | borrowMut _ _ ih | loanShr _ _ ih =>
    exact ih hle h₁ h₂
  | pair a b iha ihb =>
    simp only [Val.countSym] at hle
    simp only [valContainsSymBWithTy, Bool.or_eq_true] at h₁ h₂
    rcases h₁ with ha₁ | hb₁ <;> rcases h₂ with ha₂ | hb₂
    · exact iha (by omega) ha₁ ha₂
    · have := hpos ha₁; have := hpos hb₂; omega
    · have := hpos ha₂; have := hpos hb₁; omega
    · exact ihb (by omega) hb₁ hb₂

private theorem projOutput_symB_facts {Ω : State} {τ : Ty} {v : Val}
    {A : RegionVar → List Val × List AbsProj} (h : ProjOutput Ω τ v A) :
    (∀ σ τ', valContainsSymBWithTy v σ τ' = Bool.true → τ'.noRefInRef = Bool.true) ∧
    (∀ r w σ τ', w ∈ (A r).1 → valContainsSymBWithTy w σ τ' = Bool.true → τ'.noRefInRef = Bool.true) ∧
    (∀ r σ τ' R, AbsProj.projLoans σ τ' R ∈ (A r).2 → valContainsSymBWithTy v σ τ' = Bool.true) := by
  induction h with
  | symbolic _ _ =>
    refine ⟨fun _ _ hc => by simp [valContainsSymBWithTy] at hc,
      (by intro _ _ _ _ hm; dsimp only at hm; cases hm),
      (by intro _ _ _ _ hp; dsimp only at hp; cases hp)⟩
  | «mut» _ _ _ =>
    refine ⟨fun _ _ hc => by simp [valContainsSymBWithTy] at hc, ?_, ?_⟩
    · intro r w _ _ hm hc
      dsimp only at hm
      split at hm
      · simp only [List.mem_singleton] at hm; subst hm; simp [valContainsSymBWithTy] at hc
      · cases hm
    · intro r _ _ _ hp; dsimp only at hp; cases hp
  | @shared ρ₀ τ₀ σ₀ _ _ _ _ hnr _ =>
    refine ⟨fun _ _ hc => by simp [valContainsSymBWithTy] at hc, ?_, ?_⟩
    · intro r w σ τ' hm hc
      dsimp only at hm
      split at hm
      · simp only [List.mem_singleton] at hm; subst hm
        cases htb : τ₀.hasBorrows <;> simp [Val.mkSym, htb, valContainsSymBWithTy] at hc
        rcases hc with ⟨_, rfl⟩; exact hnr
      · cases hm
    · intro r _ _ _ hp; dsimp only at hp; cases hp
  | @sharedUnfold ρ₀ τ₀ ℓ₀ v_in A_in _ hunf _ hinner _ ih =>
    refine ⟨fun _ _ hc => by simp [valContainsSymBWithTy] at hc, ?_, ?_⟩
    · intro r w σ τ' hm hc
      rcases List.mem_append.mp hm with h1 | h2
      · by_cases hr : r == ρ₀ <;> simp only [hr, Bool.false_eq_true, ↓reduceIte, List.mem_singleton, List.not_mem_nil] at h1
        subst h1; exact ih.1 σ τ' hc
      · exact ih.2.1 r w σ τ' h2 hc
    · intro r _ _ _ hp; rw [ProjOutput.projs_eq_nil_of_canUnfoldShared hinner hunf r] at hp; cases hp
  | @symProj τ₀ σ₀ _ _ _ _ hnr =>
    refine ⟨fun σ τ' hc => by
        simp only [valContainsSymBWithTy, Bool.and_eq_true, beq_iff_eq] at hc
        exact hc.2 ▸ hnr,
      fun r _ _ _ hm => by dsimp only at hm; cases hcr : τ₀.containsRegion r <;> simp [hcr] at hm,
      fun r σ τ' R hp => by
        dsimp only at hp
        cases hcr : τ₀.containsRegion r <;>
          simp only [hcr, Bool.false_eq_true, ↓reduceIte, List.mem_singleton, List.not_mem_nil] at hp
        cases hp; simp [valContainsSymBWithTy]⟩
  | pair _ _ _ ih₀ ih₁ =>
    refine ⟨fun σ τ' hc => ?_, fun r w σ τ' hm hc => ?_, fun r σ τ' R hp => ?_⟩
    · simp only [valContainsSymBWithTy, Bool.or_eq_true] at hc
      exact hc.elim (ih₀.1 σ τ') (ih₁.1 σ τ')
    · exact (List.mem_append.mp hm).elim (fun h => ih₀.2.1 r w σ τ' h hc) (fun h => ih₁.2.1 r w σ τ' h hc)
    · simp only [valContainsSymBWithTy, Bool.or_eq_true]
      exact (List.mem_append.mp hp).imp (ih₀.2.2 r σ τ' R) (ih₁.2.2 r σ τ' R)

private theorem projOutputList_symB_facts {Ω : State} {τs : List Ty} {vs : List Val}
    {A : RegionVar → List Val × List AbsProj} (h : ProjOutputList Ω τs vs A) :
    (∀ v ∈ vs, ∀ σ τ', valContainsSymBWithTy v σ τ' = Bool.true → τ'.noRefInRef = Bool.true) ∧
    (∀ r w σ τ', w ∈ (A r).1 → valContainsSymBWithTy w σ τ' = Bool.true → τ'.noRefInRef = Bool.true) ∧
    (∀ r σ τ' R, AbsProj.projLoans σ τ' R ∈ (A r).2 → ∃ v ∈ vs, valContainsSymBWithTy v σ τ' = Bool.true) := by
  induction h with
  | nil =>
    exact ⟨by nofun, (by intro _ _ _ _ hm; dsimp only at hm; cases hm),
      (by intro _ _ _ _ hp; dsimp only at hp; cases hp)⟩
  | cons h₀ _ _ ih =>
    have hf₀ := projOutput_symB_facts h₀
    refine ⟨fun v hv σ τ' hc => (List.mem_cons.mp hv).elim (fun heq => by subst heq; exact hf₀.1 σ τ' hc) (fun hm => ih.1 v hm σ τ' hc),
      fun r w σ τ' hm hc => (List.mem_append.mp hm).elim (fun h => hf₀.2.1 r w σ τ' h hc) (fun h => ih.2.1 r w σ τ' h hc),
      fun r σ τ' R hp => by
        rcases List.mem_append.mp hp with hp₀ | hp₁
        · exact ⟨_, .head _, hf₀.2.2 r σ τ' R hp₀⟩
        · obtain ⟨v, hv, hc⟩ := ih.2.2 r σ τ' R hp₁
          exact ⟨v, .tail _ hv, hc⟩⟩

theorem InitSym.stateProjWF_of_mk {fd : FunDecl} {absIds : List AbsId}
    {A_ext A_out_params : RegionVar → List Val × List AbsProj} {paramVals : List Val}
    {A_in : List RegionAbs} {staticId : AbsId}
    (hlenAbs : absIds.length = fd.regions.length) (hnodupAbs : absIds.Nodup)
    (hext : InitExternList State.empty (fd.params.map Prod.snd) A_ext)
    (hparams : ProjOutputList State.empty (fd.params.map Prod.snd) paramVals A_out_params)
    (hdisjExtParams : ∀ ℓ, AbsMap.containsLoan A_ext ℓ →
      (paramVals.any (fun v => v.containsLoan ℓ)) = Bool.false ∧ ¬ AbsMap.containsLoan A_out_params ℓ)
    (hdisjExtParamsSym : ∀ σ, AbsMap.containsSym A_ext σ →
      (paramVals.any (fun v => v.containsSym σ)) = Bool.false ∧ ¬ AbsMap.containsSym A_out_params σ)
    (hA_in : A_in = (absIds.zip fd.regions).map (fun (id, ρ) =>
      RegionAbs.mk id [ρ] ((A_ext ρ).1 ++ (A_out_params ρ).1) ((A_ext ρ).2 ++ (A_out_params ρ).2) [] [] (!fd.isPureShrCallee)) ++
      mkStaticOutAbs staticId (A_out_params staticRegion).1)
    (hnodupVars : (fd.retVar :: (fd.params.map Prod.fst ++ fd.locals.map Prod.fst)).Nodup)
    (hnodupRegions : fd.regions.Nodup)
    (hnested : fd.nestedInnerRegions = [])
    (hself : hasSelfNestedMut fd.params fd.retTy = Bool.false)
    (houtlives : fd.outlives = [])
    (hstaticDisj : staticId ∉ absIds)
    (hnoStaticReg : fd.regions.contains staticRegion = Bool.false)
    (hparamShape : (fd.params.map Prod.snd).all Ty.staticShapeOk = Bool.true)
    {arg_llbcs : List LLBC.Val} {arg_hvs : List DataVal}
    {shrArgs : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val)}
    {muts : List InitMutLeaf} {paramShrs : List (List InitShrLeaf)}
    {syms : List InitSymLeaf} {symBs : List InitSymBLeaf}
    (hb : InitParamsBundle fd.params A_ext paramVals A_out_params
      arg_llbcs arg_hvs shrArgs muts paramShrs syms symBs) :
    StateProjWF (fd.initSymState paramVals A_in) := by
  have h_init : InitSym fd absIds A_ext paramVals (fd.initSymState paramVals A_in) :=
    .mk hlenAbs hnodupAbs hext hparams hdisjExtParams hdisjExtParamsSym hA_in hnodupVars hnodupRegions hnested hself houtlives hstaticDisj hnoStaticReg hparamShape
  obtain ⟨hpwf, _, _⟩ := InitSym.partialWF_and_loanShr h_init hnested
  have hsbf := projOutputList_symB_facts hparams
  have hno_sym_ext : ∀ r w, w ∈ (A_ext r).1 → ∀ σ, w.containsSym σ = Bool.false := by
    intro r w hw σ
    rcases (hb.ext_mem r w).mp hw with ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> rfl
  have hsym_count_le1 : ∀ σ, (fd.initSymState paramVals A_in).AtMostOneSym σ := hpwf.uniqueSym
  have hout_lm_nodup : ∀ (r : RegionVar),
      (∀ ℓ, listSumCnt (Val.countLoanMut ℓ) (A_out_params r).1 ≤ 1) →
      (((A_out_params r).1.flatMap Val.activeLoansMutData).map (fun (ℓ, d) => (SlotKey.loan ℓ, d))).Nodup := by
    intro r hlm_le
    have hout_vals : ∀ w ∈ (A_out_params r).1,
        (w.activeLoansMutData = [] ∧ ∀ ℓ', w.countLoanMut ℓ' = 0) ∨ (∃ ℓ τ', w = .loanMut ℓ τ') := fun w hw => by
      rcases (hb.out_mem r w).mp hw with ⟨e, he, _, rfl⟩ | ⟨m, _, _, rfl⟩
      · left
        have hm := hb.shr_match e he
        cases hu : e.isUnfolded <;> simp only [hu, Bool.false_eq_true, ↓reduceIte] at hm
        · rw [hm.1]; cases htb : e.τ.hasBorrows <;>
            exact ⟨by simp [Val.mkSym, htb, Val.activeLoansMutData], fun _ => by simp [Val.mkSym, htb, Val.countLoanMut]⟩
        · have hvp := hm.2.2.2.2.valProps
          exact ⟨by simp [Val.activeLoansMutData, hvp.2.2.1], fun ℓ' => by simp [Val.countLoanMut, hvp.2.1 ℓ']⟩
      · right; exact ⟨_, _, rfl⟩
    revert hlm_le hout_vals
    generalize (A_out_params r).1 = out_ws
    intro hlm_le hout_vals
    induction out_ws with
    | nil => simp
    | cons w ws ih =>
      have hih := ih
        (fun ℓ => Nat.le_trans (Nat.le_add_left _ _) (by simpa [listSumCnt] using hlm_le ℓ))
        (fun u hu => hout_vals u (.tail _ hu))
      rcases hout_vals w (.head _) with ⟨hact, _⟩ | ⟨ℓ₀, τ₀, rfl⟩
      · simp [List.flatMap_cons, hact, hih]
      · simp only [List.flatMap_cons, Val.activeLoansMutData, List.singleton_append,
          List.map_cons, List.nodup_cons]
        refine ⟨fun hm => ?_, hih⟩
        obtain ⟨⟨ℓ', τ''⟩, hm', heq⟩ := List.mem_map.mp hm
        simp only [Prod.mk.injEq, SlotKey.loan.injEq] at heq
        obtain ⟨rfl, _⟩ := heq
        obtain ⟨u, hu, hum⟩ := List.mem_flatMap.mp hm'
        have huc : 1 ≤ u.countLoanMut ℓ' := by
          rcases hout_vals u (.tail _ hu) with ⟨hact_u, _⟩ | ⟨ℓ₁, τ₁, rfl⟩
          · simp [hact_u] at hum
          · simp only [Val.activeLoansMutData, List.mem_singleton] at hum; cases hum
            simp [Val.countLoanMut]
        have hmem_le : ∀ {ys : List Val}, u ∈ ys → u.countLoanMut ℓ' ≤ listSumCnt (Val.countLoanMut ℓ') ys := by
          intro ys hm; induction ys with
          | nil => cases hm
          | cons y ys' ihy =>
            change _ ≤ Val.countLoanMut ℓ' y + listSumCnt _ ys'
            rcases List.mem_cons.mp hm with rfl | htl
            · omega
            · have := ihy htl; omega
        have hle := hlm_le ℓ'
        have hus := Nat.le_trans huc (hmem_le hu)
        dsimp only [listSumCnt] at hle hus
        simp only [List.map_cons, List.sum_cons, Val.countLoanMut, beq_self_eq_true, ↓reduceIte] at hle
        omega
  have habs_mem_cnt_le : ∀ (f : Val → Nat) {B : RegionAbs}, B ∈ (fd.initSymState paramVals A_in).abs →
      listSumCnt f B.vals ≤ absSumCnt f (fd.initSymState paramVals A_in).abs := by
    intro f B hmemB
    generalize (fd.initSymState paramVals A_in).abs = As at hmemB
    induction As with
    | nil => cases hmemB
    | cons C Cs ih =>
      change _ ≤ listSumCnt _ C.vals + absSumCnt _ Cs
      rcases List.mem_cons.mp hmemB with rfl | htl
      · exact Nat.le_add_right _ _
      · exact Nat.le_trans (ih htl) (Nat.le_add_left _ _)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- inSlotNodup
    intro A hA
    have hA_orig := hA
    rw [FunDecl.initSymState_abs, hA_in] at hA
    rcases List.mem_append.mp hA with hA | hA
    · obtain ⟨⟨id, r⟩, hz, rfl⟩ := List.mem_map.mp hA
      dsimp only [RegionAbs.inSlotData, RegionAbs.loansMutData, RegionAbs.projLoansData]
      have hlm_e : (A_ext r).1.flatMap Val.activeLoansMutData = [] :=
        List.flatMap_eq_nil_iff.mpr fun w hw => by
          rcases (hb.ext_mem r w).mp hw with ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> rfl
      have hpl_e : (A_ext r).2.filterMap AbsProj.projLoansSlotData? = [] :=
        List.filterMap_eq_nil_iff.mpr fun p hp => by
          rw [hb.ext_projs_eq r] at hp
          obtain ⟨_, _, rfl⟩ := List.mem_map.mp hp; rfl
      rw [List.flatMap_append, hlm_e, List.nil_append, List.filterMap_append, hpl_e, List.nil_append]
      rw [List.nodup_append]
      refine ⟨hout_lm_nodup r (fun ℓ => ?_), ?_, ?_⟩
      · have hamo := (atMostOneLoanMut_iff.mp (hpwf.uniqueLoanMut ℓ)).2.2.1
        have hleA := habs_mem_cnt_le (Val.countLoanMut ℓ) hA_orig
        have hle1 : listSumCnt (Val.countLoanMut ℓ) (A_out_params r).1 ≤
            listSumCnt (Val.countLoanMut ℓ) ((A_ext r).1 ++ (A_out_params r).1) := by
          rw [listSumCnt_append]; omega
        exact Nat.le_trans hle1 (Nat.le_trans hleA hamo)
      · rw [hb.out_projs_eq r]
        have hnd_filt : ((symBs.filter fun b => b.isOwned && b.τ.containsRegion r).map InitSymBLeaf.σ).Nodup :=
          (List.Sublist.map InitSymBLeaf.σ (List.filter_sublist)).nodup hb.symBs_nodup
        clear hlm_e hpl_e hno_sym_ext hsbf
        generalize symBs.filter (fun b => b.isOwned && b.τ.containsRegion r) = bs at hnd_filt
        induction bs with
        | nil => simp
        | cons b bs ih =>
          rw [List.map_cons, List.nodup_cons] at hnd_filt
          have hih := ih hnd_filt.2
          simp only [List.map_cons, List.filterMap_cons, AbsProj.projLoansSlotData?]
          cases hgb : giveBackDataTy? [r] b.τ with
          | none => exact hih
          | some d =>
            simp only [Option.map_some, List.nodup_cons]
            refine ⟨fun hm => ?_, hih⟩
            obtain ⟨p, hp_m, hp_d⟩ := List.mem_filterMap.mp hm
            obtain ⟨b', hb'_m, rfl⟩ := List.mem_map.mp hp_m
            simp only [AbsProj.projLoansSlotData?] at hp_d
            obtain ⟨d', _, heq⟩ := Option.map_eq_some_iff.mp hp_d
            simp only [Prod.mk.injEq, SlotKey.symProj.injEq] at heq
            exact hnd_filt.1 (heq.1.1 ▸ List.mem_map_of_mem hb'_m)
      · intro x hx y hy heq
        obtain ⟨⟨ℓ, τ_l⟩, _, rfl⟩ := List.mem_map.mp hx
        obtain ⟨p, hp_m, hp_d⟩ := List.mem_filterMap.mp hy
        rw [hb.out_projs_eq r] at hp_m
        obtain ⟨b, _, rfl⟩ := List.mem_map.mp hp_m
        simp only [AbsProj.projLoansSlotData?] at hp_d
        obtain ⟨d, _, rfl⟩ := Option.map_eq_some_iff.mp hp_d
        cases heq
    · obtain ⟨_, _, hvals_s, hprojs_s⟩ := mem_mkStaticOutAbs_absId hA
      simp only [RegionAbs.inSlotData, RegionAbs.loansMutData, RegionAbs.projLoansData,
        hvals_s, hprojs_s, List.filterMap_nil, List.append_nil]
      refine hout_lm_nodup staticRegion fun ℓ => ?_
      have hamo := (atMostOneLoanMut_iff.mp (hpwf.uniqueLoanMut ℓ)).2.2.1
      have hleA := habs_mem_cnt_le (Val.countLoanMut ℓ) hA_orig
      rw [hvals_s] at hleA
      exact Nat.le_trans hleA hamo
  · -- outSlotNodup
    intro A hA
    have hA_orig := hA
    rw [FunDecl.initSymState_abs, hA_in] at hA
    have hbm_out_nil : ∀ r, (A_out_params r).1.flatMap Val.activeBorrowsMutData = [] := fun r =>
      List.flatMap_eq_nil_iff.mpr fun w hw => by
        rcases (hb.out_mem r w).mp hw with ⟨e, he, _, rfl⟩ | ⟨_, _, _, rfl⟩
        · have hm := hb.shr_match e he
          cases hu : e.isUnfolded <;> simp only [hu, Bool.false_eq_true, ↓reduceIte] at hm
          · rw [hm.1]; cases htb : e.τ.hasBorrows <;> simp [Val.mkSym, htb, Val.activeBorrowsMutData]
          · simp [Val.activeBorrowsMutData, hm.2.2.2.2.valProps.2.2.2.1]
        · rfl
    rcases List.mem_append.mp hA with hA | hA
    · obtain ⟨⟨id, r⟩, hz, rfl⟩ := List.mem_map.mp hA
      dsimp only [RegionAbs.outSlotData, RegionAbs.borrowsMutData, RegionAbs.projBorrowsData]
      have hbm_o := hbm_out_nil r
      have hpb_o : (A_out_params r).2.filterMap AbsProj.projBorrowsSlotData? = [] :=
        List.filterMap_eq_nil_iff.mpr fun p hp => by
          rw [hb.out_projs_eq r] at hp
          obtain ⟨_, _, rfl⟩ := List.mem_map.mp hp; rfl
      rw [List.flatMap_append, hbm_o, List.append_nil, List.filterMap_append, hpb_o, List.append_nil]
      rw [List.nodup_append]
      refine ⟨?_, ?_, ?_⟩
      · have hbm_le : ∀ ℓ, listSumCnt (Val.countBorrowMut ℓ) (A_ext r).1 ≤ 1 := fun ℓ => by
          have hamo := (atMostOneBorrowMut_iff.mp (hpwf.uniqueBorrowMut ℓ)).2.2.1
          have hleA := habs_mem_cnt_le (Val.countBorrowMut ℓ) hA_orig
          have hle1 : listSumCnt (Val.countBorrowMut ℓ) (A_ext r).1 ≤
              listSumCnt (Val.countBorrowMut ℓ) ((A_ext r).1 ++ (A_out_params r).1) := by
            rw [listSumCnt_append]; omega
          exact Nat.le_trans hle1 (Nat.le_trans hleA hamo)
        have hext_vals : ∀ w ∈ (A_ext r).1,
            (∃ ℓ τ', w = .borrowShr ℓ τ') ∨ (∃ ℓ τ', w = .borrowMut ℓ (.ignored τ')) := fun w hw => by
          rcases (hb.ext_mem r w).mp hw with ⟨e, _, _, rfl⟩ | ⟨m, _, _, rfl⟩
          · exact .inl ⟨_, _, rfl⟩
          · exact .inr ⟨_, _, rfl⟩
        clear hbm_o hpb_o hno_sym_ext hsbf
        revert hbm_le hext_vals
        generalize (A_ext r).1 = ext_ws
        intro hbm_le hext_vals
        induction ext_ws with
        | nil => simp
        | cons w ws ih =>
          have hih := ih
            (fun ℓ => Nat.le_trans (Nat.le_add_left _ _) (by simpa [listSumCnt] using hbm_le ℓ))
            (fun u hu => hext_vals u (.tail _ hu))
          rcases hext_vals w (.head _) with ⟨ℓ₀, τ₀, rfl⟩ | ⟨ℓ₀, τ₀, rfl⟩
          · simp [Val.activeBorrowsMutData, hih]
          · simp only [List.flatMap_cons, Val.activeBorrowsMutData, List.singleton_append,
              List.map_cons, List.nodup_cons]
            refine ⟨fun hm => ?_, hih⟩
            obtain ⟨⟨ℓ', τ''⟩, hm', heq⟩ := List.mem_map.mp hm
            simp only [Prod.mk.injEq, SlotKey.loan.injEq] at heq
            obtain ⟨rfl, _⟩ := heq
            obtain ⟨u, hu, hum⟩ := List.mem_flatMap.mp hm'
            have huc : 1 ≤ u.countBorrowMut ℓ' := by
              rcases hext_vals u (.tail _ hu) with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩
              · simp [Val.activeBorrowsMutData] at hum
              · simp only [Val.activeBorrowsMutData, List.mem_singleton] at hum; cases hum
                simp [Val.countBorrowMut]
            have hmem_le : ∀ {ys : List Val}, u ∈ ys → u.countBorrowMut ℓ' ≤ listSumCnt (Val.countBorrowMut ℓ') ys := by
              intro ys hm; induction ys with
              | nil => cases hm
              | cons y ys' ihy =>
                change _ ≤ Val.countBorrowMut ℓ' y + listSumCnt _ ys'
                rcases List.mem_cons.mp hm with rfl | htl
                · omega
                · have := ihy htl; omega
            have hle := hbm_le ℓ'
            have hus := Nat.le_trans huc (hmem_le hu)
            dsimp only [listSumCnt] at hle hus
            simp only [List.map_cons, List.sum_cons, Val.countBorrowMut, beq_self_eq_true, ↓reduceIte] at hle
            omega
      · rw [hb.ext_projs_eq r]
        have hnd_filt : (((symBs.filter InitSymBLeaf.isOwned).filter fun b => b.τ.containsRegion r).map InitSymBLeaf.σ_ext).Nodup :=
          (List.Sublist.map InitSymBLeaf.σ_ext (List.filter_sublist)).nodup hb.symBs_ext_nodup
        have hflt_eq : (symBs.filter fun b => b.isOwned && b.τ.containsRegion r) =
            (symBs.filter InitSymBLeaf.isOwned).filter fun b => b.τ.containsRegion r := by
          simp [List.filter_filter, Bool.and_comm]
        rw [hflt_eq]
        clear hbm_o hpb_o hno_sym_ext hsbf hflt_eq
        generalize (symBs.filter InitSymBLeaf.isOwned).filter (fun b => b.τ.containsRegion r) = bs at hnd_filt
        induction bs with
        | nil => simp
        | cons b bs ih =>
          rw [List.map_cons, List.nodup_cons] at hnd_filt
          have hih := ih hnd_filt.2
          simp only [List.map_cons, List.filterMap_cons, AbsProj.projBorrowsSlotData?]
          cases hgb : giveBackDataTy? [r] b.τ with
          | none => exact hih
          | some d =>
            simp only [Option.map_some, List.nodup_cons]
            refine ⟨fun hm => ?_, hih⟩
            obtain ⟨p, hp_m, hp_d⟩ := List.mem_filterMap.mp hm
            obtain ⟨b', hb'_m, rfl⟩ := List.mem_map.mp hp_m
            simp only [AbsProj.projBorrowsSlotData?] at hp_d
            obtain ⟨d', _, heq⟩ := Option.map_eq_some_iff.mp hp_d
            simp only [Prod.mk.injEq, SlotKey.symProj.injEq] at heq
            exact hnd_filt.1 (heq.1.1 ▸ List.mem_map_of_mem hb'_m)
      · intro x hx y hy heq
        obtain ⟨⟨ℓ, τ_l⟩, _, rfl⟩ := List.mem_map.mp hx
        obtain ⟨p, hp_m, hp_d⟩ := List.mem_filterMap.mp hy
        rw [hb.ext_projs_eq r] at hp_m
        obtain ⟨b, _, rfl⟩ := List.mem_map.mp hp_m
        simp only [AbsProj.projBorrowsSlotData?] at hp_d
        obtain ⟨d, _, rfl⟩ := Option.map_eq_some_iff.mp hp_d
        cases heq
    · obtain ⟨_, _, hvals_s, hprojs_s⟩ := mem_mkStaticOutAbs_absId hA
      simp [RegionAbs.outSlotData, RegionAbs.borrowsMutData, RegionAbs.projBorrowsData,
        hvals_s, hprojs_s, hbm_out_nil staticRegion]
  · -- noProjBorrowsInValSymBs
    intro A hA σ τ R hpb hm
    rw [FunDecl.initSymState_abs, hA_in] at hA
    rcases List.mem_append.mp hA with hA | hA
    · obtain ⟨⟨id, r⟩, _, rfl⟩ := List.mem_map.mp hA
      have hex_sym : AbsMap.containsSym A_ext σ := by
        refine ⟨r, .inr ⟨.projBorrows σ τ R, ?_, by simp [AbsProj.containsSym]⟩⟩
        rcases List.mem_append.mp hpb with h_e | h_o
        · exact h_e
        · rw [hb.out_projs_eq r] at h_o
          obtain ⟨_, _, heq⟩ := List.mem_map.mp h_o; cases heq
      obtain ⟨hno_v, hno_a⟩ := hdisjExtParamsSym σ hex_sym
      rcases mem_stateValSymBs_iff.mp hm with ⟨id', v', hg', hcb'⟩ | ⟨B', hB', v', hv', hcb'⟩
      · have hcs := valContainsSym_of_valContainsSymB hcb'
        rcases InitSym.env_lookup_cases h_init hg' with ⟨_, rfl⟩ | ⟨_, _, hzm⟩
        · simp [Val.containsSym] at hcs
        · have hall := List.any_eq_false.mp hno_v v' (List.of_mem_zip hzm).2
          simp [hcs] at hall
      · have hcs := valContainsSym_of_valContainsSymB hcb'
        rw [FunDecl.initSymState_abs, hA_in] at hB'
        rcases List.mem_append.mp hB' with hB' | hB'
        · obtain ⟨⟨_, r'⟩, _, rfl⟩ := List.mem_map.mp hB'
          rcases List.mem_append.mp hv' with hv_e | hv_o
          · rw [hno_sym_ext r' v' hv_e σ] at hcs; cases hcs
          · exact hno_a ⟨r', .inl ⟨v', hv_o, hcs⟩⟩
        · rw [(mem_mkStaticOutAbs_absId hB').2.2.1] at hv'
          exact hno_a ⟨staticRegion, .inl ⟨v', hv', hcs⟩⟩
    · rw [(mem_mkStaticOutAbs_absId hA).2.2.2] at hpb; cases hpb
  · -- projLoansEqUpToRegions
    intro A hA σ τ hsb_val τ' R hpl
    rw [FunDecl.initSymState_abs, hA_in] at hA
    rcases List.mem_append.mp hA with hA | hA
    · obtain ⟨⟨id, r⟩, _, rfl⟩ := List.mem_map.mp hA
      have hpl_o : AbsProj.projLoans σ τ' R ∈ (A_out_params r).2 := by
        rcases List.mem_append.mp hpl with h_e | h_o
        · rw [hb.ext_projs_eq r] at h_e; obtain ⟨_, _, heq⟩ := List.mem_map.mp h_e; cases heq
        · exact h_o
      obtain ⟨v_p, hv_p, hcb_p⟩ := hsbf.2.2 r σ τ' R hpl_o
      have hlen_p : (fd.params.map Prod.fst).length = paramVals.length := by
        rw [List.length_map, InitSym.params_length h_init]
      obtain ⟨idx, hidx, hv_idx⟩ := List.getElem_of_mem hv_p
      have hidx' : idx < (fd.params.map Prod.fst).length := hlen_p ▸ hidx
      have hidx_p : idx < fd.params.length := by simpa using hidx'
      have hzm : ((fd.params.map Prod.fst)[idx], paramVals[idx]) ∈ (fd.params.map Prod.fst).zip paramVals := by
        have := List.getElem_mem (l := (fd.params.map Prod.fst).zip paramVals) (n := idx) (by simp [List.length_zip]; omega)
        simpa [List.getElem_zip] using this
      have hlook_p : (fd.initSymState paramVals A_in) (.var (fd.params.map Prod.fst)[idx]) = some v_p := by
        rw [← hv_idx]; exact InitSym.bindVars_lookup? h_init hzm
      have hcs_p : 1 ≤ v_p.countSym σ := Val.containsSym_iff_countSym_pos.mp
        (valContainsSym_of_valContainsAnySymWithTy (valContainsSymBWithTy_implies_any hcb_p))
      have hamo := atMostOneSym_iff.mp (hsym_count_le1 σ)
      have hτ_eq : τ' = τ := by
        rcases hsb_val with ⟨id', v', hg', hcb'⟩ | ⟨B', hB', w', hw', hcb'⟩
        · have hcs' : 1 ≤ v'.countSym σ := Val.containsSym_iff_countSym_pos.mp
            (valContainsSym_of_valContainsAnySymWithTy (valContainsSymBWithTy_implies_any hcb'))
          have hid_eq : id' = .var (fd.params.map Prod.fst)[idx] :=
            Classical.byContradiction fun hne => by
              have hf := hamo.2.1 _ _ _ _ hne hg' hlook_p hcs'
              omega
          subst hid_eq; rw [hlook_p] at hg'; cases hg'
          exact valContainsSymBWithTy_unique_of_count_le_one (hamo.1 _ _ hlook_p) hcb_p hcb'
        · exfalso; apply hamo.2.2.2
          refine ⟨⟨_, _, hlook_p, hcs_p⟩, ?_⟩
          have hpos := Val.containsSym_iff_countSym_pos.mp
            (valContainsSym_of_valContainsAnySymWithTy (valContainsSymBWithTy_implies_any hcb'))
          have mem_le : ∀ {ys : List Val}, w' ∈ ys → w'.countSym σ ≤ listSumCnt (Val.countSym σ) ys := by
            intro ys hm; induction ys with
            | nil => cases hm
            | cons y ys ih =>
              change _ ≤ y.countSym σ + listSumCnt _ ys
              rcases List.mem_cons.mp hm with rfl | htl
              · omega
              · have := ih htl; omega
          exact Nat.le_trans hpos (Nat.le_trans (mem_le hw') (habs_mem_cnt_le (Val.countSym σ) hB'))
      rw [← hτ_eq]
    · rw [(mem_mkStaticOutAbs_absId hA).2.2.2] at hpl; cases hpl
  · -- projLoansRefRegionMatch
    intro A hA σ τ hsb_val τ' R hpl
    rw [FunDecl.initSymState_abs, hA_in] at hA
    rcases List.mem_append.mp hA with hA | hA
    · obtain ⟨⟨id, r⟩, _, rfl⟩ := List.mem_map.mp hA
      have hpl_o : AbsProj.projLoans σ τ' R ∈ (A_out_params r).2 := by
        rcases List.mem_append.mp hpl with h_e | h_o
        · rw [hb.ext_projs_eq r] at h_e; obtain ⟨_, _, heq⟩ := List.mem_map.mp h_e; cases heq
        · exact h_o
      obtain ⟨v_p, hv_p, hcb_p⟩ := hsbf.2.2 r σ τ' R hpl_o
      have hlen_p : (fd.params.map Prod.fst).length = paramVals.length := by
        rw [List.length_map, InitSym.params_length h_init]
      obtain ⟨idx, hidx, hv_idx⟩ := List.getElem_of_mem hv_p
      have hidx' : idx < (fd.params.map Prod.fst).length := hlen_p ▸ hidx
      have hidx_p : idx < fd.params.length := by simpa using hidx'
      have hzm : ((fd.params.map Prod.fst)[idx], paramVals[idx]) ∈ (fd.params.map Prod.fst).zip paramVals := by
        have := List.getElem_mem (l := (fd.params.map Prod.fst).zip paramVals) (n := idx) (by simp [List.length_zip]; omega)
        simpa [List.getElem_zip] using this
      have hlook_p : (fd.initSymState paramVals A_in) (.var (fd.params.map Prod.fst)[idx]) = some v_p := by
        rw [← hv_idx]; exact InitSym.bindVars_lookup? h_init hzm
      have hcs_p : 1 ≤ v_p.countSym σ := Val.containsSym_iff_countSym_pos.mp
        (valContainsSym_of_valContainsAnySymWithTy (valContainsSymBWithTy_implies_any hcb_p))
      have hamo := atMostOneSym_iff.mp (hsym_count_le1 σ)
      have hτ_eq : τ' = τ := by
        rcases hsb_val with ⟨id', v', hg', hcb'⟩ | ⟨B', hB', w', hw', hcb'⟩
        · have hcs' : 1 ≤ v'.countSym σ := Val.containsSym_iff_countSym_pos.mp
            (valContainsSym_of_valContainsAnySymWithTy (valContainsSymBWithTy_implies_any hcb'))
          have hid_eq : id' = .var (fd.params.map Prod.fst)[idx] :=
            Classical.byContradiction fun hne => by
              have hf := hamo.2.1 _ _ _ _ hne hg' hlook_p hcs'
              omega
          subst hid_eq; rw [hlook_p] at hg'; cases hg'
          exact valContainsSymBWithTy_unique_of_count_le_one (hamo.1 _ _ hlook_p) hcb_p hcb'
        · exfalso; apply hamo.2.2.2
          refine ⟨⟨_, _, hlook_p, hcs_p⟩, ?_⟩
          have hpos := Val.containsSym_iff_countSym_pos.mp
            (valContainsSym_of_valContainsAnySymWithTy (valContainsSymBWithTy_implies_any hcb'))
          have mem_le : ∀ {ys : List Val}, w' ∈ ys → w'.countSym σ ≤ listSumCnt (Val.countSym σ) ys := by
            intro ys hm; induction ys with
            | nil => cases hm
            | cons y ys ih =>
              change _ ≤ y.countSym σ + listSumCnt _ ys
              rcases List.mem_cons.mp hm with rfl | htl
              · omega
              · have := ih htl; omega
          exact Nat.le_trans hpos (Nat.le_trans (mem_le hw') (habs_mem_cnt_le (Val.countSym σ) hB'))
      rw [← hτ_eq]; exact tyRefRegionsMatch_refl R τ'
    · rw [(mem_mkStaticOutAbs_absId hA).2.2.2] at hpl; cases hpl
  · -- noRefInRef
    intro σ τ hsb_val
    have hnr : τ.noRefInRef = Bool.true := by
      rcases hsb_val with ⟨id', v', hg', hcb'⟩ | ⟨B', hB', w', hw', hcb'⟩
      · rcases InitSym.env_lookup_cases h_init hg' with ⟨_, rfl⟩ | ⟨_, _, hzm⟩
        · simp [valContainsSymBWithTy] at hcb'
        · exact hsbf.1 v' (List.of_mem_zip hzm).2 σ τ hcb'
      · rw [FunDecl.initSymState_abs, hA_in] at hB'
        rcases List.mem_append.mp hB' with hB' | hB'
        · obtain ⟨⟨_, r'⟩, _, rfl⟩ := List.mem_map.mp hB'
          rcases List.mem_append.mp hw' with hw_e | hw_o
          · rcases (hb.ext_mem r' w').mp hw_e with ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;>
              simp [valContainsSymBWithTy] at hcb'
          · exact hsbf.2.1 r' w' σ τ hw_o hcb'
        · rw [(mem_mkStaticOutAbs_absId hB').2.2.1] at hw'
          exact hsbf.2.1 staticRegion w' σ τ hw' hcb'
    exact tyNoRefInRef_of_noRefInRef hnr
  · -- projLoanRegionsNodup
    intro σ
    have hstat_nil : (mkStaticOutAbs staticId (A_out_params staticRegion).1).flatMap
        (fun A => (A.projs.filter fun q => q.isProjLoans && (q.symId == σ)).flatMap AbsProj.regions) = [] :=
      List.flatMap_eq_nil_iff.mpr fun A hA => by simp [(mem_mkStaticOutAbs_absId hA).2.2.2]
    rw [FunDecl.initSymState_abs, hA_in, List.flatMap_append, hstat_nil, List.append_nil, List.flatMap_map]
    have h_sub : (absIds.zip fd.regions).flatMap (fun p =>
        ((RegionAbs.mk p.1 [p.2] ((A_ext p.2).1 ++ (A_out_params p.2).1)
            ((A_ext p.2).2 ++ (A_out_params p.2).2) [] [] (!fd.isPureShrCallee)).projs.filter
          fun q => q.isProjLoans && (q.symId == σ)).flatMap AbsProj.regions) |>.Sublist fd.regions := by
      have hstep : ∀ p : AbsId × RegionVar,
          (((RegionAbs.mk p.1 [p.2] ((A_ext p.2).1 ++ (A_out_params p.2).1)
            ((A_ext p.2).2 ++ (A_out_params p.2).2) [] [] (!fd.isPureShrCallee)).projs.filter
            fun q => q.isProjLoans && (q.symId == σ)).flatMap AbsProj.regions).Sublist [p.2] := by
        intro ⟨_, r⟩
        dsimp only
        rw [List.filter_append, hb.ext_projs_eq r, hb.out_projs_eq r]
        have hf_e : ((symBs.filter fun b => b.isOwned && b.τ.containsRegion r).map
            fun b => AbsProj.projBorrows b.σ_ext b.τ [r]).filter (fun q => q.isProjLoans && (q.symId == σ)) = [] :=
          List.filter_eq_nil_iff.mpr fun q hq => by
            obtain ⟨_, _, rfl⟩ := List.mem_map.mp hq; simp [AbsProj.isProjLoans]
        rw [hf_e, List.nil_append]
        have hnd_filt : ((symBs.filter fun b => b.isOwned && b.τ.containsRegion r).map InitSymBLeaf.σ).Nodup :=
          (List.Sublist.map InitSymBLeaf.σ (List.filter_sublist)).nodup hb.symBs_nodup
        have hf_len : (((symBs.filter fun b => b.isOwned && b.τ.containsRegion r).map
            fun b => AbsProj.projLoans b.σ b.τ [r]).filter (fun q => q.isProjLoans && (q.symId == σ))).length ≤ 1 := by
          clear hf_e
          generalize symBs.filter (fun b => b.isOwned && b.τ.containsRegion r) = bs at hnd_filt
          induction bs with
          | nil => simp
          | cons b bs ih =>
            rw [List.map_cons, List.nodup_cons] at hnd_filt
            simp only [List.map_cons, List.filter_cons, AbsProj.isProjLoans, AbsProj.symId, Bool.true_and]
            by_cases hs : b.σ == σ
            · simp only [hs, ↓reduceIte, List.length_cons]
              have heq : b.σ = σ := beq_iff_eq.mp hs; subst heq
              have hnil : ((bs.map fun b => AbsProj.projLoans b.σ b.τ [r]).filter
                  fun q => q.isProjLoans && (q.symId == b.σ)) = [] :=
                List.filter_eq_nil_iff.mpr fun q hq => by
                  obtain ⟨b', hb', rfl⟩ := List.mem_map.mp hq
                  have hne : b'.σ ≠ b.σ := fun h => hnd_filt.1 (h ▸ List.mem_map_of_mem hb')
                  simp [AbsProj.symId, beq_false_of_ne hne]
              simp only [AbsProj.isProjLoans, AbsProj.symId] at hnil ⊢
              rw [hnil]; simp
            · simp only [hs, Bool.false_eq_true, ↓reduceIte]; exact ih hnd_filt.2
        generalize hps : (((symBs.filter fun b => b.isOwned && b.τ.containsRegion r).map
            fun b => AbsProj.projLoans b.σ b.τ [r]).filter (fun q => q.isProjLoans && (q.symId == σ))) = qs at hf_len
        cases qs with
        | nil => simp
        | cons q qs =>
          cases qs with
          | nil =>
            have hq_mem : q ∈ (symBs.filter fun b => b.isOwned && b.τ.containsRegion r).map
                fun b => AbsProj.projLoans b.σ b.τ [r] := by
              have := List.mem_filter.mp (hps ▸ List.mem_cons_self)
              exact this.1
            obtain ⟨b, _, rfl⟩ := List.mem_map.mp hq_mem
            simp [AbsProj.regions]
          | cons _ _ => simp at hf_len
      have hflat_sub : ∀ (ps : List (AbsId × RegionVar)) (f : AbsId × RegionVar → List RegionVar),
          (∀ p ∈ ps, (f p).Sublist [p.2]) →
          (ps.flatMap f).Sublist (ps.map Prod.snd) := by
        intro ps f hf
        induction ps with
        | nil => simp
        | cons p ps ih =>
          simp only [List.flatMap_cons, List.map_cons]
          exact (hf p (.head _)).append (ih fun q hq => hf q (.tail _ hq))
      have hs1 := hflat_sub (absIds.zip fd.regions) _ fun p _ => hstep p
      have hid := zip_map_snd_eq hlenAbs id
      simp only [id_eq, List.map_id] at hid
      rwa [hid] at hs1
    exact h_sub.nodup hnodupRegions

theorem InitSym.extSymCtxPin_of_mk {fd : FunDecl} {absIds : List AbsId}
    {A_ext A_out_params : RegionVar → List Val × List AbsProj} {paramVals : List Val}
    {A_in : List RegionAbs} {staticId : AbsId}
    (hlenAbs : absIds.length = fd.regions.length) (hnodupAbs : absIds.Nodup)
    (hext : InitExternList State.empty (fd.params.map Prod.snd) A_ext)
    (hparams : ProjOutputList State.empty (fd.params.map Prod.snd) paramVals A_out_params)
    (hdisjExtParams : ∀ ℓ, AbsMap.containsLoan A_ext ℓ →
      (paramVals.any (fun v => v.containsLoan ℓ)) = Bool.false ∧ ¬ AbsMap.containsLoan A_out_params ℓ)
    (hdisjExtParamsSym : ∀ σ, AbsMap.containsSym A_ext σ →
      (paramVals.any (fun v => v.containsSym σ)) = Bool.false ∧ ¬ AbsMap.containsSym A_out_params σ)
    (hA_in : A_in = (absIds.zip fd.regions).map (fun (id, ρ) =>
      RegionAbs.mk id [ρ] ((A_ext ρ).1 ++ (A_out_params ρ).1) ((A_ext ρ).2 ++ (A_out_params ρ).2) [] [] (!fd.isPureShrCallee)) ++
      mkStaticOutAbs staticId (A_out_params staticRegion).1)
    (hnodupVars : (fd.retVar :: (fd.params.map Prod.fst ++ fd.locals.map Prod.fst)).Nodup)
    (hnodupRegions : fd.regions.Nodup)
    (hnested : fd.nestedInnerRegions = [])
    (hself : hasSelfNestedMut fd.params fd.retTy = Bool.false)
    (houtlives : fd.outlives = [])
    (hstaticDisj : staticId ∉ absIds)
    (hnoStaticReg : fd.regions.contains staticRegion = Bool.false)
    (hparamShape : (fd.params.map Prod.snd).all Ty.staticShapeOk = Bool.true)
    (hparam_regs : ∀ p ∈ fd.params, ∀ ρ ∈ p.2.nonStaticRegions, ρ ∈ fd.regions)
    {arg_llbcs : List LLBC.Val} {arg_hvs : List DataVal}
    {shrArgs : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val)}
    {muts : List InitMutLeaf} {paramShrs : List (List InitShrLeaf)}
    {syms : List InitSymLeaf} {symBs : List InitSymBLeaf}
    (hb : InitParamsBundle fd.params A_ext paramVals A_out_params
      arg_llbcs arg_hvs shrArgs muts paramShrs syms symBs) :
    ExtSymCtxPin (initExtSymCtx symBs) (initSymCtx symBs) (fd.initSymState paramVals A_in) := by
  have h_init : InitSym fd absIds A_ext paramVals (fd.initSymState paramVals A_in) :=
    .mk hlenAbs hnodupAbs hext hparams hdisjExtParams hdisjExtParamsSym hA_in hnodupVars hnodupRegions hnested hself houtlives hstaticDisj hnoStaticReg hparamShape
  intro σ sr hext_ctx
  simp only [initExtSymCtx, Option.map_eq_some_iff] at hext_ctx
  obtain ⟨b, hfind_b, rfl⟩ := hext_ctx
  have hb_filt := List.mem_of_find?_eq_some hfind_b
  have hσ_eq : b.σ_ext = σ := beq_iff_eq.mp (List.find?_some (p := fun x : InitSymBLeaf => x.σ_ext == σ) hfind_b)
  have hb_mem := (List.mem_filter.mp hb_filt).1
  have hb_own := (List.mem_filter.mp hb_filt).2
  obtain ⟨r₀, hcr₀⟩ := Ty.exists_containsRegion_of_hasBorrows b.hasBorrows
  have hpb₀ : AbsProj.projBorrows σ b.τ [r₀] ∈ (A_ext r₀).2 := by
    rw [hb.ext_projs_eq r₀, ← hσ_eq]
    exact List.mem_map_of_mem (List.mem_filter.mpr ⟨hb_mem, by simp [hb_own, hcr₀]⟩)
  have hex_sym : AbsMap.containsSym A_ext σ :=
    ⟨r₀, .inr ⟨.projBorrows σ b.τ [r₀], hpb₀, by simp [AbsProj.containsSym]⟩⟩
  obtain ⟨hno_v, hno_a⟩ := hdisjExtParamsSym σ hex_sym
  have hr₀_fd : r₀ ∈ fd.regions := by
    obtain ⟨τ_p, hτ_p, hr₀_p⟩ := initExternList_projBorrows_mem_nonStaticRegions hext hparamShape hpb₀
    obtain ⟨p, hp_m, rfl⟩ := List.mem_map.mp hτ_p
    exact hparam_regs p hp_m r₀ hr₀_p
  obtain ⟨idx, hidx, hr₀_idx⟩ := List.getElem_of_mem hr₀_fd
  have hmem_zip : (absIds[idx]'(hlenAbs ▸ hidx), fd.regions[idx]) ∈ absIds.zip fd.regions := by
    have := List.getElem_mem (l := absIds.zip fd.regions) (n := idx) (by simp [List.length_zip, hlenAbs, hidx])
    simpa [List.getElem_zip] using this
  rw [hr₀_idx] at hmem_zip
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨RegionAbs.mk (absIds[idx]'(hlenAbs ▸ hidx)) [r₀]
        ((A_ext r₀).1 ++ (A_out_params r₀).1) ((A_ext r₀).2 ++ (A_out_params r₀).2) [] [] (!fd.isPureShrCallee),
      ?_, b.τ, [r₀], List.mem_append_left _ hpb₀⟩
    rw [FunDecl.initSymState_abs, hA_in]; exact List.mem_append_left _ (List.mem_map_of_mem hmem_zip)
  · intro A hA p hp_m hp_l heq_sym
    rw [FunDecl.initSymState_abs, hA_in] at hA
    rcases List.mem_append.mp hA with hA | hA
    · obtain ⟨⟨id, r⟩, _, rfl⟩ := List.mem_map.mp hA
      rcases List.mem_append.mp hp_m with h_e | h_o
      · rw [hb.ext_projs_eq r] at h_e
        obtain ⟨b', _, rfl⟩ := List.mem_map.mp h_e
        simp [AbsProj.isProjLoans] at hp_l
      · have hnp : p.isPending = Bool.false := by
          cases p <;> simp_all [AbsProj.isProjLoans, AbsProj.isPending, AbsProj.isPendingProjLoans, AbsProj.isPendingProjBorrows]
        exact hno_a ⟨r, .inr ⟨p, h_o, by simp [AbsProj.containsSym_iff_symId_of_not_pending hnp, heq_sym]⟩⟩
    · rw [(mem_mkStaticOutAbs_absId hA).2.2.2] at hp_m; cases hp_m
  · rintro (⟨id, v, hg, hcs⟩ | ⟨A, hA, hcs⟩)
    · rcases InitSym.env_lookup_cases h_init hg with ⟨_, rfl⟩ | ⟨_, _, hzm⟩
      · simp [Val.containsSym] at hcs
      · have hall := List.any_eq_false.mp hno_v v (List.of_mem_zip hzm).2
        simp [hcs] at hall
    · rw [FunDecl.initSymState_abs, hA_in] at hA
      obtain ⟨w, hw, hws⟩ := List.any_eq_true.mp hcs
      rcases List.mem_append.mp hA with hA | hA
      · obtain ⟨⟨id, r⟩, _, rfl⟩ := List.mem_map.mp hA
        rcases List.mem_append.mp hw with hw_e | hw_o
        · rcases (hb.ext_mem r w).mp hw_e with ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;>
            simp [Val.containsSym] at hws
        · exact hno_a ⟨r, .inl ⟨w, hw_o, hws⟩⟩
      · rw [(mem_mkStaticOutAbs_absId hA).2.2.1] at hw
        exact hno_a ⟨staticRegion, .inl ⟨w, hw, hws⟩⟩
  · have hfind_none : symBs.find? (fun x => x.σ == σ) = none := by
      cases hf : symBs.find? (fun x => x.σ == σ) with
      | none => rfl
      | some b' =>
        exfalso
        have hb'_m := List.mem_of_find?_eq_some hf
        have hb'_σ : b'.σ = σ := beq_iff_eq.mp (List.find?_some (p := fun x : InitSymBLeaf => x.σ == σ) hf)
        obtain ⟨s, hs_m, hs_eq⟩ := List.mem_map.mp (hb.symB_sub_syms b' hb'_m)
        have hs_σ : s.σ = b'.σ := congrArg Prod.fst hs_eq
        rcases hb.sym_occurs s hs_m with hc_v | ⟨r, hw | hp⟩
        · rw [hs_σ, hb'_σ] at hc_v
          rw [hno_v] at hc_v; cases hc_v
        · obtain ⟨w, hw_m, hws⟩ := hw
          rw [hs_σ, hb'_σ] at hws
          exact hno_a ⟨r, .inl ⟨w, hw_m, hws⟩⟩
        · obtain ⟨p, hp_m, hps⟩ := hp
          rw [hs_σ, hb'_σ] at hps
          exact hno_a ⟨r, .inr ⟨p, hp_m, hps⟩⟩
    simp [initSymCtx, hfind_none, initExtSymCtx, hfind_b]
