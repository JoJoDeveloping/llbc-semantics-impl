import LeanDev.LLBCSharp.IrisWP.OwnVal
import LeanDev.LLBCSharp.Basic.RefinementITree

/-!
# Projector Split / Merge Lemmas (`OwnValSplitProj`)

Bridges `OwnVal.adtMutBackIdxs` / `OwnVal.peelAdtGB` with `RefinementITree`'s
`adtMutBackIdxsGB` / `peelAdtGBData` / `buildAdtGB` / `splitGB` / `mergeGB`,
and proves splitting/merging theorems for `ProjResShr` (`ProjResShr_split_merge`)
and `ProjResMut` (`ProjResMut_split`, `ProjResMut_merge`) under `isProjMaskSplit`.
-/

namespace LeanDev.LLBCSharp.IrisWP

open _root_.Iris _root_.Iris.Std _root_.Iris.Algebra _root_.Iris.BI
open _root_.Iris.ProofMode
open LeanDev.LLBC.Iris

/-! ## Section 1: Pure `peelAdtGB` / `buildAdtGB` & `isProjMaskSplit` Bridges -/

theorem adtMutBackIdxs_eq_GB (R : List LLBCSharp.RegionVar) (s : LLBC.AdtSpec) :
    adtMutBackIdxs R s = LLBCSharp.adtMutBackIdxsGB R s :=
  rfl

private theorem peelAdtGB_snoc_of_ne_nil {xs : List Nat} (hne : xs ≠ []) (i : Nat) (gb : DataVal) :
    peelAdtGB (xs ++ [i]) gb =
      match gb with
      | .pair r l => (peelAdtGB xs r).map (· ++ [(i, l)])
      | _ => none := by
  cases hrx : xs.reverse with
  | nil => exact absurd (by simpa using congrArg List.reverse hrx) hne
  | cons _ _ => cases gb <;> simp [peelAdtGB, List.reverse_append, hrx] <;> rfl

private theorem peelAdtGBData_snoc_of_ne_nil {xs : List Nat} (hne : xs ≠ []) (i : Nat) (gb : DataVal) :
    LLBCSharp.peelAdtGBData (xs ++ [i]) gb =
      match gb with
      | .pair r l => (LLBCSharp.peelAdtGBData xs r).map (· ++ [(i, l)])
      | _ => none := by
  cases hrx : xs.reverse with
  | nil => exact absurd (by simpa using congrArg List.reverse hrx) hne
  | cons _ _ => cases gb <;> simp [LLBCSharp.peelAdtGBData, List.reverse_append, hrx] <;> rfl

private theorem list_snoc_ind {α : Type _} {motive : List α → Prop}
    (nil : motive []) (snoc : ∀ xs x, motive xs → motive (xs ++ [x])) (l : List α) : motive l := by
  suffices h : ∀ r : List α, motive r.reverse by simpa using h l.reverse
  intro r; induction r with
  | nil => exact nil
  | cons x r ih => simpa [List.reverse_cons] using snoc r.reverse x ih

theorem peelAdtGB_eq_Data (idxs : List Nat) (gb : DataVal) :
    peelAdtGB idxs gb = LLBCSharp.peelAdtGBData idxs gb := by
  induction idxs using list_snoc_ind generalizing gb with
  | nil => rfl
  | snoc xs i ih =>
    cases xs with
    | nil => rfl
    | cons _ _ =>
      rw [peelAdtGB_snoc_of_ne_nil (List.cons_ne_nil _ _), peelAdtGBData_snoc_of_ne_nil (List.cons_ne_nil _ _)]
      cases gb with | pair r _ => simp [ih r] | _ => rfl

private theorem buildAdtGB_snoc_of_ne_nil {vals : List DataVal} (hne : vals ≠ []) (v : DataVal)
    {gb : DataVal} (h : LLBCSharp.buildAdtGB vals = some gb) :
    LLBCSharp.buildAdtGB (vals ++ [v]) = some (.pair gb v) := by
  cases vals with
  | nil => exact absurd rfl hne
  | cons _ _ => dsimp only [LLBCSharp.buildAdtGB, List.cons_append] at h ⊢; cases h; simp [List.foldl_append]

private theorem zip_snoc {α β : Type _} : ∀ {xs : List α} {ys : List β} (x : α) (y : β),
    xs.length = ys.length → (xs ++ [x]).zip (ys ++ [y]) = xs.zip ys ++ [(x, y)]
  | [], [], _, _, _ => rfl
  | _ :: _, _ :: _, x, y, h => by simp [List.zip_cons_cons, zip_snoc x y (by simpa using h)]

theorem peelAdtGB_buildAdtGB_eq {idxs : List Nat} {vals : List DataVal} {gb : DataVal}
    (hne : idxs ≠ []) (hlen : idxs.length = vals.length) (hbuild : LLBCSharp.buildAdtGB vals = some gb) :
    peelAdtGB idxs gb = some (idxs.zip vals) := by
  induction idxs using list_snoc_ind generalizing vals gb with
  | nil => exact absurd rfl hne
  | snoc xs i ih =>
    induction vals using list_snoc_ind with
    | nil => simp at hlen
    | snoc vs v _ =>
      simp only [List.length_append, List.length_singleton, Nat.add_right_cancel_iff] at hlen
      cases xs with
      | nil =>
        have hnil := List.eq_nil_of_length_eq_zero hlen.symm; subst hnil
        simp only [List.nil_append, LLBCSharp.buildAdtGB, List.foldl_nil] at hbuild ⊢; cases hbuild; rfl
      | cons x xs' =>
        cases vs with
        | nil => simp at hlen
        | cons u us =>
          have hsub_eq : LLBCSharp.buildAdtGB (u :: us) = some (us.foldl (fun acc y => .pair acc y) u) := rfl
          rw [buildAdtGB_snoc_of_ne_nil (List.cons_ne_nil _ _) v hsub_eq] at hbuild; cases hbuild
          rw [peelAdtGB_snoc_of_ne_nil (List.cons_ne_nil _ _)]; dsimp only
          rw [ih (List.cons_ne_nil _ _) hlen hsub_eq]
          simp only [Option.map_some, Option.some.injEq, List.cons_append, List.zip_cons_cons,
            List.cons.injEq, _root_.true_and]
          exact (zip_snoc i v (Nat.succ.inj hlen)).symm

theorem peelAdtGBData_buildAdtGB_eq {idxs : List Nat} {vals : List DataVal} {gb : DataVal}
    (hne : idxs ≠ []) (hlen : idxs.length = vals.length) (hbuild : LLBCSharp.buildAdtGB vals = some gb) :
    LLBCSharp.peelAdtGBData idxs gb = some (idxs.zip vals) :=
  (peelAdtGB_eq_Data idxs gb).symm ▸ peelAdtGB_buildAdtGB_eq hne hlen hbuild

private theorem peelAdtGB_eq_some_props :
    ∀ {idxs : List Nat} {gb : DataVal} {pairs : List (Nat × DataVal)},
      peelAdtGB idxs gb = some pairs →
      pairs.map Prod.fst = idxs ∧ LLBCSharp.buildAdtGB (pairs.map Prod.snd) = some gb := by
  intro idxs; induction idxs using list_snoc_ind with
  | nil => intro _ _ h; cases h
  | snoc xs i ih =>
    intro gb pairs h; cases xs with
    | nil => rw [List.nil_append] at h; cases h; exact ⟨rfl, rfl⟩
    | cons _ _ =>
      rw [peelAdtGB_snoc_of_ne_nil (List.cons_ne_nil _ _)] at h
      cases gb with
      | pair gb_rest gb_last =>
        dsimp only at h
        cases hp : peelAdtGB _ gb_rest with
        | none => rw [hp] at h; cases h
        | some rest =>
          rw [hp, Option.map_some, Option.some.injEq] at h; subst h
          obtain ⟨hfst, hbuild⟩ := ih hp
          have hne_vals : rest.map Prod.snd ≠ [] := fun hn => by cases rest <;> simp at hn hfst
          exact ⟨by simp [hfst], by simpa [List.map_append] using buildAdtGB_snoc_of_ne_nil hne_vals gb_last hbuild⟩
      | _ => cases h

theorem isProjMaskSplit_symm {τ τ₁ τ₂ : LLBCSharp.Ty} {Rs R₁ R₂ : List LLBCSharp.RegionVar}
    (h : LLBCSharp.isProjMaskSplit τ Rs τ₁ R₁ τ₂ R₂ = Bool.true) :
    LLBCSharp.isProjMaskSplit τ Rs τ₂ R₂ τ₁ R₁ = Bool.true := by
  simp only [LLBCSharp.isProjMaskSplit, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true] at h ⊢
  rcases h with ⟨⟨⟨heq₁, heq₂⟩, hzip⟩, hand⟩
  have hlen : (LLBCSharp.projPosMask τ₁ R₁).length = (LLBCSharp.projPosMask τ₂ R₂).length := by
    simp only [LLBCSharp.projPosMask_length]; exact (heq₁.symm.trans heq₂).allRegions_length
  refine ⟨⟨⟨heq₂, heq₁⟩, ?_⟩, fun b hb => ?_⟩
  · rw [hzip]; exact List.ext_getElem (by simp [hlen]) fun _ _ _ => by simp [Bool.or_comm]
  · rcases List.mem_iff_getElem.mp hb with ⟨i, hi, rfl⟩
    simp only [List.length_zipWith] at hi
    have hmem := hand _ (List.getElem_mem (by simpa [hlen] using hi))
    simpa [Bool.and_comm] using hmem

private theorem list_zipWith_append' {α β γ : Type _} (f : α → β → γ) :
    ∀ {xs₁ xs₂ : List α} {ys₁ ys₂ : List β}, xs₁.length = ys₁.length →
      List.zipWith f (xs₁ ++ xs₂) (ys₁ ++ ys₂) = List.zipWith f xs₁ ys₁ ++ List.zipWith f xs₂ ys₂
  | [], _, [], _, _ => rfl
  | _ :: _, _, _ :: _, _, h => by simp [list_zipWith_append' f (Nat.succ.inj h)]

private theorem list_append_inj_of_length' {α : Type _} :
    ∀ {a₁ a₂ b₁ b₂ : List α}, a₁.length = b₁.length → a₁ ++ a₂ = b₁ ++ b₂ → a₁ = b₁ ∧ a₂ = b₂
  | [], _, [], _, _, h => ⟨rfl, h⟩
  | _ :: _, _, _ :: _, _, hl, h => by
    simp only [List.cons_append, List.cons.injEq] at h
    have ⟨ht1, ht2⟩ := list_append_inj_of_length' (Nat.succ.inj hl) h.2; exact ⟨by rw [h.1, ht1], ht2⟩

private def maskSplitOn (R R₁ R₂ xs xs₁ xs₂ : List LLBCSharp.RegionVar) : Bool :=
  (xs.map (R.contains ·) == List.zipWith (· || ·) (xs₁.map (R₁.contains ·)) (xs₂.map (R₂.contains ·))) &&
  (List.zipWith (· && ·) (xs₁.map (R₁.contains ·)) (xs₂.map (R₂.contains ·))).all (!·)

private theorem maskSplitOn_append {R R₁ R₂ a b a₁ b₁ a₂ b₂ : List LLBCSharp.RegionVar}
    (ha₁ : a.length = a₁.length) (ha₂ : a.length = a₂.length)
    (h : maskSplitOn R R₁ R₂ (a ++ b) (a₁ ++ b₁) (a₂ ++ b₂) = Bool.true) :
    maskSplitOn R R₁ R₂ a a₁ a₂ = Bool.true ∧ maskSplitOn R R₁ R₂ b b₁ b₂ = Bool.true := by
  simp only [maskSplitOn, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.map_append] at h ⊢
  rcases h with ⟨hzip, hand⟩
  have hlen12 : (a₁.map (R₁.contains ·)).length = (a₂.map (R₂.contains ·)).length := by simp; omega
  rw [list_zipWith_append' _ hlen12] at hzip hand
  have hlen_zw : (a.map (R.contains ·)).length =
      (List.zipWith (· || ·) (a₁.map (R₁.contains ·)) (a₂.map (R₂.contains ·))).length := by simp [List.length_zipWith]; omega
  obtain ⟨hz1, hz2⟩ := list_append_inj_of_length' hlen_zw hzip
  exact ⟨⟨hz1, fun x hx => hand x (List.mem_append_left _ hx)⟩, ⟨hz2, fun x hx => hand x (List.mem_append_right _ hx)⟩⟩

private theorem maskSplitOn_getElem {R R₁ R₂ xs xs₁ xs₂ : List LLBCSharp.RegionVar}
    (h₁ : xs.length = xs₁.length) (h₂ : xs.length = xs₂.length)
    (hm : maskSplitOn R R₁ R₂ xs xs₁ xs₂ = Bool.true) {idx : Nat} (hlt : idx < xs.length) :
    R.contains xs[idx] = (R₁.contains (xs₁[idx]'(h₁ ▸ hlt)) || R₂.contains (xs₂[idx]'(h₂ ▸ hlt))) ∧
      !(R₁.contains (xs₁[idx]'(h₁ ▸ hlt)) && R₂.contains (xs₂[idx]'(h₂ ▸ hlt))) = Bool.true := by
  simp only [maskSplitOn, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hm
  have hget := congrArg (fun l => l[idx]?) hm.1
  have hi_zw : idx < (List.zipWith (· || ·) (xs₁.map (R₁.contains ·)) (xs₂.map (R₂.contains ·))).length := by
    simp [Nat.lt_min.mpr ⟨h₁ ▸ hlt, h₂ ▸ hlt⟩]
  rw [List.getElem?_eq_getElem (by simpa using hlt), List.getElem?_eq_getElem hi_zw, List.getElem_map,
      List.getElem_zipWith, List.getElem_map, List.getElem_map, Option.some.injEq] at hget
  have hi_zw2 : idx < (List.zipWith (· && ·) (xs₁.map (R₁.contains ·)) (xs₂.map (R₂.contains ·))).length := by
    simp [Nat.lt_min.mpr ⟨h₁ ▸ hlt, h₂ ▸ hlt⟩]
  have hmem := hm.2 _ (List.getElem_mem hi_zw2)
  rw [List.getElem_zipWith, List.getElem_map, List.getElem_map] at hmem
  exact ⟨hget, hmem⟩

@[reducible] private def regBackFold (R : List LLBCSharp.RegionVar) (name : LLBC.AdtName)
    (l : List (LLBCSharp.RegionVar × Option LLBC.ModelTy)) (acc : Option DataTy) : Option DataTy :=
  l.foldl (fun a x => match x.snd with
    | some m => if R.contains x.fst then LLBCSharp.combinePairBackTy a (some (LLBCSharp.modelTyToBackDataTy name m)) else a
    | none => a) acc

private theorem foldl_regBack_none_iff (R : List LLBCSharp.RegionVar) (name : LLBC.AdtName) :
    ∀ (l : List (LLBCSharp.RegionVar × Option LLBC.ModelTy)) (acc : Option DataTy),
      regBackFold R name l acc = none ↔ acc = none ∧ ∀ p ∈ l, ∀ m, p.2 = some m → R.contains p.1 = Bool.false
  | [], acc => by simp [regBackFold]
  | (ρ, bm) :: tl, acc => by
    dsimp only [regBackFold] at *
    simp only [List.foldl_cons]
    rw [show List.foldl _ _ tl = regBackFold R name tl _ from rfl, foldl_regBack_none_iff R name tl]
    simp only [List.mem_cons, forall_eq_or_imp]
    cases bm with
    | none => simp
    | some m =>
      cases hR : R.contains ρ
      · simp
      · simp only [↓reduceIte, Option.some.injEq, forall_eq', Bool.true_eq_false]
        constructor
        · rintro ⟨hc, _⟩; cases acc <;> cases hc
        · rintro ⟨_, hf, _⟩; exact False.elim hf

private theorem regBack_none_iff_idx (R : List LLBCSharp.RegionVar) (name : LLBC.AdtName)
    (rs : List LLBCSharp.RegionVar) (bms : List (Option LLBC.ModelTy)) :
    regBackFold R name (rs.zip bms) none = none ↔
      ∀ (idx : Nat) (h : idx < min rs.length bms.length) (m : LLBC.ModelTy),
        bms[idx] = some m → R.contains rs[idx] = Bool.false := by
  rw [foldl_regBack_none_iff]; simp only [_root_.true_and]; constructor
  · intro h idx hlt m hm
    have hmem : (rs[idx], bms[idx]) ∈ rs.zip bms := by
      have : idx < (rs.zip bms).length := by simp [hlt]
      simpa [List.getElem_zip] using List.getElem_mem this
    exact h _ hmem m hm
  · intro h p hp m hm
    rcases List.mem_iff_getElem.mp hp with ⟨idx, hi, rfl⟩
    simp only [List.length_zip, Nat.lt_min] at hi; simp only [List.getElem_zip] at hm ⊢
    exact h idx (Nat.lt_min.mpr hi) m hm

private theorem combinePairBackTy_eq_none (a b : Option DataTy) :
    LLBCSharp.combinePairBackTy a b = none ↔ a = none ∧ b = none := by
  cases a <;> cases b <;> simp [LLBCSharp.combinePairBackTy]

private theorem llbc_ty_allRegions_length_eq :
    ∀ {τ₁ τ₂ : LLBC.Ty}, LLBC.Ty.EqUpToRegions τ₁ τ₂ → τ₁.allRegions.length = τ₂.allRegions.length
  | .bool, .bool, _ | .int, .int, _ | .unit, .unit, _ | .rawPtr _, .rawPtr _, .rawPtr _ => rfl
  | .pair _ _, .pair _ _, .pair h₀ h₁ | .sum _ _, .sum _ _, .sum h₀ h₁ => by
    simp [LLBC.Ty.allRegions, llbc_ty_allRegions_length_eq h₀, llbc_ty_allRegions_length_eq h₁]
  | .ref _ _, .ref _ _, .ref _ _ h | .refMut _ _, .refMut _ _, .refMut _ _ h
  | .unsafeCell _, .unsafeCell _, .unsafeCell h => by simp [LLBC.Ty.allRegions, llbc_ty_allRegions_length_eq h]
  | .adt _, .adt _, .adt (.mk hlen hargs) => by
    simp [LLBC.Ty.allRegions, LLBC.AdtSpec.allRegions, List.length_append, hlen, llbc_tyList_allRegions_length_eq hargs]
where
  llbc_tyList_allRegions_length_eq :
      ∀ {l₁ l₂ : LLBC.TyList}, LLBC.TyList.EqUpToRegions l₁ l₂ → l₁.allRegions.length = l₂.allRegions.length
    | .nil, .nil, _ => rfl
    | .cons _ _, .cons _ _, .cons hhd htl => by
      simp [LLBC.TyList.allRegions, llbc_ty_allRegions_length_eq hhd, llbc_tyList_allRegions_length_eq htl]

private theorem isProjMaskSplit_adt_decomp {s s₁ s₂ : LLBC.AdtSpec} {Rs R₁ R₂ : List LLBCSharp.RegionVar}
    (h : LLBCSharp.isProjMaskSplit (.adt s) Rs (.adt s₁) R₁ (.adt s₂) R₂ = Bool.true) :
    LLBC.AdtSpec.EqUpToRegions s s₁ ∧ LLBC.AdtSpec.EqUpToRegions s s₂ ∧
      maskSplitOn Rs R₁ R₂ s.regionArgs s₁.regionArgs s₂.regionArgs = Bool.true ∧
      maskSplitOn Rs R₁ R₂ s.typeArgs.allRegions s₁.typeArgs.allRegions s₂.typeArgs.allRegions = Bool.true := by
  simp only [LLBCSharp.isProjMaskSplit, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true] at h
  rcases h with ⟨⟨⟨heq₁, heq₂⟩, hzip⟩, hand⟩
  cases heq₁ with | adt hs₁ => cases heq₂ with | adt hs₂ =>
  have hmask : maskSplitOn Rs R₁ R₂ (s.regionArgs ++ s.typeArgs.allRegions)
      (s₁.regionArgs ++ s₁.typeArgs.allRegions) (s₂.regionArgs ++ s₂.typeArgs.allRegions) = Bool.true := by
    simp only [maskSplitOn, Bool.and_eq_true, beq_iff_eq, List.all_eq_true]
    simpa [LLBCSharp.projPosMask, LLBCSharp.Ty.allRegions, LLBC.AdtSpec.allRegions_eq, List.map_append] using And.intro hzip hand
  obtain ⟨hm_reg, hm_args⟩ := maskSplitOn_append hs₁.regionArgs_length_eq hs₂.regionArgs_length_eq hmask
  exact ⟨hs₁, hs₂, hm_reg, hm_args⟩

private theorem iff_and_dist {A A₁ A₂ B B₁ B₂ : Prop} (hA : A ↔ A₁ ∧ A₂) (hB : B ↔ B₁ ∧ B₂) :
    (A ∧ B) ↔ (A₁ ∧ B₁) ∧ (A₂ ∧ B₂) :=
  ⟨fun ⟨a, b⟩ => ⟨⟨(hA.mp a).1, (hB.mp b).1⟩, ⟨(hA.mp a).2, (hB.mp b).2⟩⟩,
   fun ⟨⟨a₁, b₁⟩, ⟨a₂, b₂⟩⟩ => ⟨hA.mpr ⟨a₁, a₂⟩, hB.mpr ⟨b₁, b₂⟩⟩⟩

mutual
private theorem giveBackDataTyList?_none_of_maskSplit {Rs R₁ R₂ : List LLBCSharp.RegionVar} :
    ∀ {l l₁ l₂ : LLBC.TyList}, LLBC.TyList.EqUpToRegions l l₁ → LLBC.TyList.EqUpToRegions l l₂ →
      maskSplitOn Rs R₁ R₂ l.allRegions l₁.allRegions l₂.allRegions = Bool.true →
      (LLBCSharp.giveBackDataTyList? Rs l = none ↔
        LLBCSharp.giveBackDataTyList? R₁ l₁ = none ∧ LLBCSharp.giveBackDataTyList? R₂ l₂ = none)
  | .nil, .nil, .nil, _, _, _ => by simp [LLBCSharp.giveBackDataTyList?]
  | .cons _ _, .cons _ _, .cons _ _, .cons hhd₁ htl₁, .cons hhd₂ htl₂, hm => by
    simp only [LLBC.TyList.allRegions] at hm
    obtain ⟨hm_hd, hm_tl⟩ := maskSplitOn_append (llbc_ty_allRegions_length_eq hhd₁) (llbc_ty_allRegions_length_eq hhd₂) hm
    simp only [LLBCSharp.giveBackDataTyList?, combinePairBackTy_eq_none]
    exact iff_and_dist (giveBackDataTyLLBC?_none_of_maskSplit hhd₁ hhd₂ hm_hd)
      (giveBackDataTyList?_none_of_maskSplit htl₁ htl₂ hm_tl)

private theorem combineAdtBackTys_none_of_maskSplit {Rs R₁ R₂ : List LLBCSharp.RegionVar} :
    ∀ {s s₁ s₂ : LLBC.AdtSpec}, LLBC.AdtSpec.EqUpToRegions s s₁ → LLBC.AdtSpec.EqUpToRegions s s₂ →
      maskSplitOn Rs R₁ R₂ s.allRegions s₁.allRegions s₂.allRegions = Bool.true →
      (LLBCSharp.combineAdtBackTys Rs s = none ↔
        LLBCSharp.combineAdtBackTys R₁ s₁ = none ∧ LLBCSharp.combineAdtBackTys R₂ s₂ = none)
  | .mk name _ _ _ _ rs bms, .mk _ _ _ _ _ rs₁ _, .mk _ _ _ _ _ rs₂ _,
    .mk hlen₁ hargs₁, .mk hlen₂ hargs₂, hm => by
    simp only [LLBC.AdtSpec.allRegions] at hm
    obtain ⟨hm_rs, hm_args⟩ := maskSplitOn_append hlen₁ hlen₂ hm
    have iha := giveBackDataTyList?_none_of_maskSplit hargs₁ hargs₂ hm_args
    change LLBCSharp.combinePairBackTy (regBackFold Rs name (rs.zip bms) none) _ = none ↔ _
    simp only [LLBCSharp.combineAdtBackTys, combinePairBackTy_eq_none]
    have hreg_iff : regBackFold Rs name (rs.zip bms) none = none ↔
        regBackFold R₁ name (rs₁.zip bms) none = none ∧ regBackFold R₂ name (rs₂.zip bms) none = none := by
      rw [regBack_none_iff_idx Rs name rs bms, regBack_none_iff_idx R₁ name rs₁ bms, regBack_none_iff_idx R₂ name rs₂ bms]
      simp only [← hlen₁, ← hlen₂]
      refine ⟨fun h => ⟨fun idx hlt m hm' => ?_, fun idx hlt m hm' => ?_⟩, fun ⟨h₁, h₂⟩ idx hlt m hm' => ?_⟩
      · have hr := (maskSplitOn_getElem hlen₁ hlen₂ hm_rs (Nat.lt_of_lt_of_le hlt (Nat.min_le_left _ _))).1
        have hz := h idx hlt m hm'; rw [hr, Bool.or_eq_false_iff] at hz; exact hz.1
      · have hr := (maskSplitOn_getElem hlen₁ hlen₂ hm_rs (Nat.lt_of_lt_of_le hlt (Nat.min_le_left _ _))).1
        have hz := h idx hlt m hm'; rw [hr, Bool.or_eq_false_iff] at hz; exact hz.2
      · have hr := (maskSplitOn_getElem hlen₁ hlen₂ hm_rs (Nat.lt_of_lt_of_le hlt (Nat.min_le_left _ _))).1
        rw [hr, h₁ idx hlt m hm', h₂ idx hlt m hm', Bool.or_self]
    exact iff_and_dist hreg_iff iha

private theorem giveBackDataTyLLBC?_none_of_maskSplit {Rs R₁ R₂ : List LLBCSharp.RegionVar} :
    ∀ {τ τ₁ τ₂ : LLBC.Ty}, LLBC.Ty.EqUpToRegions τ τ₁ → LLBC.Ty.EqUpToRegions τ τ₂ →
      maskSplitOn Rs R₁ R₂ τ.allRegions τ₁.allRegions τ₂.allRegions = Bool.true →
      (LLBCSharp.giveBackDataTyLLBC? Rs τ = none ↔
        LLBCSharp.giveBackDataTyLLBC? R₁ τ₁ = none ∧ LLBCSharp.giveBackDataTyLLBC? R₂ τ₂ = none)
  | .bool, .bool, .bool, _, _, _ | .int, .int, .int, _, _, _ | .unit, .unit, .unit, _, _, _
  | .rawPtr _, .rawPtr _, .rawPtr _, _, _, _ | .unsafeCell _, .unsafeCell _, .unsafeCell _, _, _, _
  | .ref _ _, .ref _ _, .ref _ _, _, _, _ => by simp [LLBCSharp.giveBackDataTyLLBC?]
  | .refMut ρ _, .refMut ρ₁ _, .refMut ρ₂ _, .refMut _ _ h₁, .refMut _ _ h₂, hm => by
    simp only [LLBC.Ty.allRegions] at hm
    obtain ⟨hm_ρ, hm_in⟩ := maskSplitOn_append (by rfl : [ρ].length = [ρ₁].length) (by rfl : [ρ].length = [ρ₂].length) hm
    have hρ := (maskSplitOn_getElem (by rfl : [ρ].length = [ρ₁].length) (by rfl : [ρ].length = [ρ₂].length) hm_ρ (idx := 0) (by simp)).1
    have ih := giveBackDataTyLLBC?_none_of_maskSplit h₁ h₂ hm_in
    simp only [LLBCSharp.giveBackDataTyLLBC?]; cases hR1 : R₁.contains ρ₁ <;> cases hR2 : R₂.contains ρ₂ <;> simp_all
  | .pair _ _, .pair _ _, .pair _ _, .pair ha₁ hb₁, .pair ha₂ hb₂, hm => by
    simp only [LLBC.Ty.allRegions] at hm
    obtain ⟨hm_a, hm_b⟩ := maskSplitOn_append (llbc_ty_allRegions_length_eq ha₁) (llbc_ty_allRegions_length_eq ha₂) hm
    simp only [LLBCSharp.giveBackDataTyLLBC?, combinePairBackTy_eq_none]
    exact iff_and_dist (giveBackDataTyLLBC?_none_of_maskSplit ha₁ ha₂ hm_a) (giveBackDataTyLLBC?_none_of_maskSplit hb₁ hb₂ hm_b)
  | .sum a b, .sum a₁ b₁, .sum a₂ b₂, .sum ha₁ hb₁, .sum ha₂ hb₂, hm => by
    simp only [LLBC.Ty.allRegions] at hm
    obtain ⟨hm_a, hm_b⟩ := maskSplitOn_append (llbc_ty_allRegions_length_eq ha₁) (llbc_ty_allRegions_length_eq ha₂) hm
    have iha := giveBackDataTyLLBC?_none_of_maskSplit ha₁ ha₂ hm_a
    have ihb := giveBackDataTyLLBC?_none_of_maskSplit hb₁ hb₂ hm_b
    simp only [LLBCSharp.giveBackDataTyLLBC?]
    cases h0 : LLBCSharp.giveBackDataTyLLBC? Rs a <;> cases h0' : LLBCSharp.giveBackDataTyLLBC? Rs b <;>
      cases h1 : LLBCSharp.giveBackDataTyLLBC? R₁ a₁ <;> cases h1' : LLBCSharp.giveBackDataTyLLBC? R₁ b₁ <;>
      cases h2 : LLBCSharp.giveBackDataTyLLBC? R₂ a₂ <;> cases h2' : LLBCSharp.giveBackDataTyLLBC? R₂ b₂ <;> simp_all
  | .adt _, .adt _, .adt _, .adt hs₁, .adt hs₂, hm => by
    simp only [LLBC.Ty.allRegions] at hm; exact combineAdtBackTys_none_of_maskSplit hs₁ hs₂ hm
end

theorem giveBackDataTy?_none_of_isProjMaskSplit
    {τ τ₁ τ₂ : LLBCSharp.Ty} {Rs R₁ R₂ : List LLBCSharp.RegionVar}
    (hsplit : LLBCSharp.isProjMaskSplit τ Rs τ₁ R₁ τ₂ R₂ = Bool.true) :
    LLBCSharp.giveBackDataTy? Rs τ = none ↔
      (LLBCSharp.giveBackDataTy? R₁ τ₁ = none ∧ LLBCSharp.giveBackDataTy? R₂ τ₂ = none) := by
  induction τ generalizing τ₁ τ₂ with
  | bool | int | unit | rawPtr _ | unsafeCell _ | ref _ _ =>
    obtain ⟨h₁, h₂⟩ := LLBCSharp.isProjMaskSplit_eqUpToRegions hsplit; cases h₁; cases h₂; simp [LLBCSharp.giveBackDataTy?]
  | refMut ρ a ih =>
    obtain ⟨ρ₁, a₁, ρ₂, a₂, rfl, rfl, hρ, _, hsub⟩ := LLBCSharp.isProjMaskSplit_refMut hsplit
    have iha := ih hsub; simp only [LLBCSharp.giveBackDataTy?]
    cases h1 : R₁.contains ρ₁ <;> cases h2 : R₂.contains ρ₂ <;> simp_all
  | pair a b iha ihb =>
    obtain ⟨a₁, b₁, a₂, b₂, rfl, rfl, ha, hb⟩ := LLBCSharp.isProjMaskSplit_pair hsplit
    simp only [LLBCSharp.giveBackDataTy?, combinePairBackTy_eq_none]; exact iff_and_dist (iha ha) (ihb hb)
  | sum a b iha ihb =>
    obtain ⟨a₁, b₁, a₂, b₂, rfl, rfl, ha, hb⟩ := LLBCSharp.isProjMaskSplit_sum hsplit
    have iha' := iha ha; have ihb' := ihb hb; simp only [LLBCSharp.giveBackDataTy?]
    cases h0 : LLBCSharp.giveBackDataTy? Rs a <;> cases h0' : LLBCSharp.giveBackDataTy? Rs b <;>
      cases h1 : LLBCSharp.giveBackDataTy? R₁ a₁ <;> cases h1' : LLBCSharp.giveBackDataTy? R₁ b₁ <;>
      cases h2 : LLBCSharp.giveBackDataTy? R₂ a₂ <;> cases h2' : LLBCSharp.giveBackDataTy? R₂ b₂ <;> simp_all
  | adt s =>
    obtain ⟨h₁, h₂⟩ := LLBCSharp.isProjMaskSplit_eqUpToRegions hsplit
    cases h₁ with | @adt _ s₁ hs₁ => cases h₂ with | @adt _ s₂ hs₂ =>
    obtain ⟨_, _, hm_reg, hm_args⟩ := isProjMaskSplit_adt_decomp hsplit
    have hm : maskSplitOn Rs R₁ R₂ s.allRegions s₁.allRegions s₂.allRegions = Bool.true := by
      simp only [LLBC.AdtSpec.allRegions_eq, maskSplitOn, Bool.and_eq_true, beq_iff_eq,
        List.all_eq_true, List.map_append] at hm_reg hm_args ⊢
      have hlen12 : (s₁.regionArgs.map (R₁.contains ·)).length = (s₂.regionArgs.map (R₂.contains ·)).length := by
        simp only [List.length_map]; exact hs₁.regionArgs_length_eq.symm.trans hs₂.regionArgs_length_eq
      rw [list_zipWith_append' _ hlen12]
      refine ⟨by rw [hm_reg.1, hm_args.1], fun x hx => ?_⟩
      rw [list_zipWith_append' _ hlen12] at hx
      rcases List.mem_append.mp hx with hx | hx
      · exact hm_reg.2 x hx
      · exact hm_args.2 x hx
    exact combineAdtBackTys_none_of_maskSplit hs₁ hs₂ hm

theorem giveBackDataTy?_isSome_of_isProjMaskSplit
    {τ τ₁ τ₂ : LLBCSharp.Ty} {Rs R₁ R₂ : List LLBCSharp.RegionVar}
    (hsplit : LLBCSharp.isProjMaskSplit τ Rs τ₁ R₁ τ₂ R₂ = Bool.true) :
    (LLBCSharp.giveBackDataTy? Rs τ).isSome =
      ((LLBCSharp.giveBackDataTy? R₁ τ₁).isSome || (LLBCSharp.giveBackDataTy? R₂ τ₂).isSome) := by
  have h := giveBackDataTy?_none_of_isProjMaskSplit hsplit
  cases h0 : LLBCSharp.giveBackDataTy? Rs τ <;> cases h1 : LLBCSharp.giveBackDataTy? R₁ τ₁ <;>
    cases h2 : LLBCSharp.giveBackDataTy? R₂ τ₂ <;> simp_all

private theorem adtMutBackIdxs_eq_empty_iff (R : List LLBCSharp.RegionVar) (s : LLBC.AdtSpec) :
    (adtMutBackIdxs R s).isEmpty = Bool.true ↔
      regBackFold R s.name (s.regionArgs.zip s.regionBackModels) none = none := by
  rw [regBack_none_iff_idx, List.isEmpty_iff_length_eq_zero, List.length_eq_zero_iff]; constructor
  · intro hnil idx hlt m hm
    cases hc : R.contains s.regionArgs[idx]
    · rfl
    · have hmem : idx ∈ adtMutBackIdxs R s := by
        simp only [adtMutBackIdxs, List.mem_filter, List.mem_range,
          List.getElem?_eq_getElem (Nat.lt_of_lt_of_le hlt (Nat.min_le_left _ _)),
          List.getElem?_eq_getElem (Nat.lt_of_lt_of_le hlt (Nat.min_le_right _ _)), hm]
        exact ⟨Nat.lt_of_lt_of_le hlt (Nat.min_le_left _ _), hc⟩
      rw [hnil] at hmem; cases hmem
  · intro h; rw [List.eq_nil_iff_forall_not_mem]; intro idx hmem
    simp only [adtMutBackIdxs, List.mem_filter, List.mem_range] at hmem
    obtain ⟨hlt1, hcond⟩ := hmem
    cases hbm : s.regionBackModels[idx]? with
    | none => simp [List.getElem?_eq_getElem hlt1, hbm] at hcond
    | some obm => cases obm with
      | none => simp [List.getElem?_eq_getElem hlt1, hbm] at hcond
      | some m =>
        have hlt2 := (List.getElem?_eq_some_iff.mp hbm).1
        have hF := h idx (Nat.lt_min.mpr ⟨hlt1, hlt2⟩) m
          (by have hg := List.getElem?_eq_getElem hlt2; rw [hbm] at hg; exact Option.some.inj hg.symm)
        simp only [List.getElem?_eq_getElem hlt1, hbm] at hcond; rw [hcond] at hF; cases hF

private theorem sublist_filter_of_imp {α : Type _} (p q : α → Bool) :
    ∀ (l : List α), (∀ x ∈ l, p x = Bool.true → q x = Bool.true) → (l.filter p).Sublist (l.filter q)
  | [], _ => .slnil
  | x :: xs, h => by
    have htl := sublist_filter_of_imp p q xs fun y hy => h y (List.mem_cons_of_mem _ hy)
    simp only [List.filter_cons]; cases hp : p x
    · cases hq : q x
      · exact htl
      · exact .cons _ htl
    · rw [h x List.mem_cons_self hp]; exact .cons_cons _ htl

private theorem sorted_nodup_of_filter_range (p : Nat → Bool) (n : Nat) :
    (List.range n).filter p |>.Pairwise (· < ·) :=
  (List.pairwise_iff_getElem.mpr fun _ _ _ _ h => by simp [h]).sublist List.filter_sublist

private theorem adtBackIdxs_split_gen (isMut : Bool)
    (backIdxs : List LLBCSharp.RegionVar → LLBC.AdtSpec → List Nat)
    (hdef : ∀ R s, backIdxs R s = (List.range s.regionArgs.length).filter fun idx =>
      match s.regionArgs[idx]?, s.regionBackModels[idx]? with
      | some ρ, some obm => if (if isMut then obm.isSome else obm.isNone) then R.contains ρ else Bool.false
      | _, _ => Bool.false)
    {s s₁ s₂ : LLBC.AdtSpec} {Rs R₁ R₂ : List LLBCSharp.RegionVar}
    (hsplit : LLBCSharp.isProjMaskSplit (.adt s) Rs (.adt s₁) R₁ (.adt s₂) R₂ = Bool.true) :
    List.Disjoint (backIdxs R₁ s₁) (backIdxs R₂ s₂) ∧
    (backIdxs R₁ s₁).Pairwise (· < ·) ∧ (backIdxs R₂ s₂).Pairwise (· < ·) ∧ (backIdxs Rs s).Pairwise (· < ·) ∧
    (backIdxs R₁ s₁).Sublist (backIdxs Rs s) ∧ (backIdxs R₂ s₂).Sublist (backIdxs Rs s) ∧
    (List.range s.regionArgs.length).filter (fun idx => (backIdxs R₁ s₁).contains idx || (backIdxs R₂ s₂).contains idx) = backIdxs Rs s ∧
    (backIdxs R₁ s₁ ++ backIdxs R₂ s₂).Perm (backIdxs Rs s) := by
  obtain ⟨hs₁, hs₂, hm_reg, _⟩ := isProjMaskSplit_adt_decomp hsplit
  have hlen₁ := hs₁.regionArgs_length_eq; have hlen₂ := hs₂.regionArgs_length_eq
  have hbms₁ := hs₁.regionBackModels_eq; have hbms₂ := hs₂.regionBackModels_eq
  have hmem_eq : ∀ idx, idx < s.regionArgs.length →
      (decide (idx ∈ backIdxs Rs s) = ((backIdxs R₁ s₁).contains idx || (backIdxs R₂ s₂).contains idx)) ∧
      !((backIdxs R₁ s₁).contains idx && (backIdxs R₂ s₂).contains idx) = Bool.true := by
    intro idx hlt; obtain ⟨hor, hand⟩ := maskSplitOn_getElem hlen₁ hlen₂ hm_reg hlt
    simp only [hdef, List.contains_eq_mem, List.mem_filter, List.mem_range, hlt, hlen₁ ▸ hlt, hlen₂ ▸ hlt,
      _root_.true_and, List.getElem?_eq_getElem, ← hbms₁, ← hbms₂]
    cases s.regionBackModels[idx]? with
    | none => simp
    | some obm =>
      cases hfl : (if isMut then obm.isSome else obm.isNone)
      · simp [hfl]
      · simp only [hfl, ↓reduceIte, Bool.decide_eq_true]
        simp only [List.contains_eq_mem, Bool.decide_eq_true] at hor hand
        exact ⟨hor, hand⟩
  have hdisj : List.Disjoint (backIdxs R₁ s₁) (backIdxs R₂ s₂) := fun idx h1 h2 => by
    have hlt1 : idx < s.regionArgs.length := by
      rw [hdef] at h1; simp only [List.mem_filter, List.mem_range] at h1; exact Nat.lt_of_lt_of_eq h1.1 hlen₁.symm
    have hnd := (hmem_eq idx hlt1).2
    simp only [List.contains_iff_mem.mpr h1, List.contains_iff_mem.mpr h2] at hnd; cases hnd
  have hsub_gen : ∀ (R' : List LLBCSharp.RegionVar) (s' : LLBC.AdtSpec) (hlen : s.regionArgs.length = s'.regionArgs.length)
      (himp : ∀ idx, idx ∈ backIdxs R' s' → ((backIdxs R₁ s₁).contains idx || (backIdxs R₂ s₂).contains idx) = Bool.true),
      (backIdxs R' s').Sublist (backIdxs Rs s) := by
    intro R' s' hlen himp; rw [hdef, hdef, ← hlen]
    refine sublist_filter_of_imp _ _ _ fun idx hidx hp => ?_
    have hlt := List.mem_range.mp hidx
    have hmem : idx ∈ backIdxs R' s' := by rw [hdef]; simp only [List.mem_filter, List.mem_range, ← hlen]; exact ⟨hlt, hp⟩
    have hmem_s : idx ∈ backIdxs Rs s := of_decide_eq_true ((hmem_eq idx hlt).1.trans (himp idx hmem))
    rw [hdef] at hmem_s; exact (List.mem_filter.mp hmem_s).2
  have hsub1 := hsub_gen R₁ s₁ hlen₁ fun idx h => by simp [List.contains_eq_mem, h]
  have hsub2 := hsub_gen R₂ s₂ hlen₂ fun idx h => by simp [List.contains_eq_mem, h]
  have hfilt : (List.range s.regionArgs.length).filter
      (fun idx => (backIdxs R₁ s₁).contains idx || (backIdxs R₂ s₂).contains idx) = backIdxs Rs s := by
    rw [hdef Rs s]; refine List.filter_congr fun idx hidx => ?_
    have hlt := List.mem_range.mp hidx
    rw [← (hmem_eq idx hlt).1, hdef Rs s]; simp only [List.mem_filter, List.mem_range, hlt, _root_.true_and]
    cases match s.regionArgs[idx]?, s.regionBackModels[idx]? with
      | some ρ, some obm => if (if isMut then obm.isSome else obm.isNone) = true then Rs.contains ρ else false
      | _, _ => false <;> simp
  have hp1 : (backIdxs R₁ s₁).Pairwise (· < ·) := by rw [hdef]; exact sorted_nodup_of_filter_range _ _
  have hp2 : (backIdxs R₂ s₂).Pairwise (· < ·) := by rw [hdef]; exact sorted_nodup_of_filter_range _ _
  have hps : (backIdxs Rs s).Pairwise (· < ·) := by rw [hdef]; exact sorted_nodup_of_filter_range _ _
  have hnd12 := List.nodup_append.mpr ⟨hp1.imp Nat.ne_of_lt, hp2.imp Nat.ne_of_lt, fun _ ha _ hb heq => hdisj ha (heq ▸ hb)⟩
  have hperm : (backIdxs R₁ s₁ ++ backIdxs R₂ s₂).Perm (backIdxs Rs s) := by
    refine (List.perm_ext_iff_of_nodup hnd12 (hps.imp Nat.ne_of_lt)).mpr fun idx => ⟨fun h => ?_, fun hs => ?_⟩
    · rcases List.mem_append.mp h with h | h
      · exact hsub1.mem h
      · exact hsub2.mem h
    · have hlt : idx < s.regionArgs.length := by rw [hdef] at hs; simp only [List.mem_filter, List.mem_range] at hs; omega
      have hor := (hmem_eq idx hlt).1; rw [decide_eq_true hs, eq_comm, Bool.or_eq_true] at hor
      simpa [List.contains_iff_mem] using hor
  exact ⟨hdisj, hp1, hp2, hps, hsub1, hsub2, hfilt, hperm⟩

theorem adtMutBackIdxs_split_disj_and_merged
    {s s₁ s₂ : LLBC.AdtSpec} {Rs R₁ R₂ : List LLBCSharp.RegionVar}
    (hsplit : LLBCSharp.isProjMaskSplit (.adt s) Rs (.adt s₁) R₁ (.adt s₂) R₂ = Bool.true) :
    List.Disjoint (adtMutBackIdxs R₁ s₁) (adtMutBackIdxs R₂ s₂) ∧
    (adtMutBackIdxs R₁ s₁).Pairwise (· < ·) ∧ (adtMutBackIdxs R₂ s₂).Pairwise (· < ·) ∧
    (adtMutBackIdxs Rs s).Pairwise (· < ·) ∧
    (adtMutBackIdxs R₁ s₁).Sublist (adtMutBackIdxs Rs s) ∧
    (adtMutBackIdxs R₂ s₂).Sublist (adtMutBackIdxs Rs s) ∧
    (List.range s.regionArgs.length).filter
      (fun idx => (adtMutBackIdxs R₁ s₁).contains idx || (adtMutBackIdxs R₂ s₂).contains idx) = adtMutBackIdxs Rs s ∧
    (adtMutBackIdxs R₁ s₁ ++ adtMutBackIdxs R₂ s₂).Perm (adtMutBackIdxs Rs s) := by
  refine adtBackIdxs_split_gen Bool.true adtMutBackIdxs (fun R s => ?_) hsplit
  dsimp only [adtMutBackIdxs]; congr 1; funext idx
  cases s.regionArgs[idx]? <;> cases s.regionBackModels[idx]? with
  | none => rfl | some obm => cases obm <;> rfl

theorem adtShrBackIdxs_split_disj_and_merged
    {s s₁ s₂ : LLBC.AdtSpec} {Rs R₁ R₂ : List LLBCSharp.RegionVar}
    (hsplit : LLBCSharp.isProjMaskSplit (.adt s) Rs (.adt s₁) R₁ (.adt s₂) R₂ = Bool.true) :
    List.Disjoint (adtShrBackIdxs R₁ s₁) (adtShrBackIdxs R₂ s₂) ∧
    (adtShrBackIdxs R₁ s₁).Pairwise (· < ·) ∧ (adtShrBackIdxs R₂ s₂).Pairwise (· < ·) ∧
    (adtShrBackIdxs Rs s).Pairwise (· < ·) ∧
    (adtShrBackIdxs R₁ s₁).Sublist (adtShrBackIdxs Rs s) ∧
    (adtShrBackIdxs R₂ s₂).Sublist (adtShrBackIdxs Rs s) ∧
    (List.range s.regionArgs.length).filter
      (fun idx => (adtShrBackIdxs R₁ s₁).contains idx || (adtShrBackIdxs R₂ s₂).contains idx) = adtShrBackIdxs Rs s ∧
    (adtShrBackIdxs R₁ s₁ ++ adtShrBackIdxs R₂ s₂).Perm (adtShrBackIdxs Rs s) := by
  refine adtBackIdxs_split_gen Bool.false adtShrBackIdxs (fun R s => ?_) hsplit
  dsimp only [adtShrBackIdxs]; congr 1; funext idx
  cases s.regionArgs[idx]? <;> cases s.regionBackModels[idx]? with
  | none => rfl | some obm => cases obm <;> rfl

/-! ## Section 2: `ProjResShr_split_merge` -/

private theorem false_equiv_false_sep_any {GF : BundledGFunctors} (P : IProp GF) :
    iprop(False) ⊣⊢ iprop(False ∗ P) := ⟨BI.false_elim, BI.sep_elim_left.trans BI.false_elim⟩

private theorem false_equiv_any_sep_false {GF : BundledGFunctors} (P : IProp GF) :
    iprop(False) ⊣⊢ iprop(P ∗ False) := ⟨BI.false_elim, BI.sep_elim_right.trans BI.false_elim⟩

private theorem adt_eqUpToRegions_single_equiv {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {γt : LLBC.ThreadId} {Rs R : List LLBCSharp.RegionVar}
    {s s' s_llbc : LLBC.AdtSpec} (hs' : LLBC.AdtSpec.EqUpToRegions s s')
    (entry : LLBC.Iris.SemAdtEntry hlc GF s_llbc) (key : LLBC.ModelVal)
    (hperm : (adtShrBackIdxs R s').Perm (adtShrBackIdxs Rs s)) :
    iprop(⌜LLBC.AdtSpec.EqUpToRegions s_llbc s⌝ ∗ adtProjListShr γt Rs s entry key) ⊣⊢
      iprop(⌜LLBC.AdtSpec.EqUpToRegions s_llbc s'⌝ ∗ adtProjListShr γt R s' entry key) := by
  dsimp only [adtProjListShr]; constructor
  · iintro ⟨%heq, H⟩; isplit; · ipureintro; exact heq.trans hs'
    iapply (BI.BigSepL.bigSepL_perm hperm.symm).mp; iexact H
  · iintro ⟨%heq', H⟩; isplit; · ipureintro; exact heq'.trans hs'.symm
    iapply (BI.BigSepL.bigSepL_perm hperm).mp; iexact H

private theorem adt_eqUpToRegions_equiv {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {γt : LLBC.ThreadId} {Rs R₁ R₂ : List LLBCSharp.RegionVar}
    {s s₁ s₂ s_llbc : LLBC.AdtSpec}
    (hs₁ : LLBC.AdtSpec.EqUpToRegions s s₁) (hs₂ : LLBC.AdtSpec.EqUpToRegions s s₂)
    (entry : LLBC.Iris.SemAdtEntry hlc GF s_llbc) (key : LLBC.ModelVal)
    (hperm : (adtShrBackIdxs R₁ s₁ ++ adtShrBackIdxs R₂ s₂).Perm (adtShrBackIdxs Rs s)) :
    iprop(⌜LLBC.AdtSpec.EqUpToRegions s_llbc s⌝ ∗ adtProjListShr γt Rs s entry key) ⊣⊢
      iprop((⌜LLBC.AdtSpec.EqUpToRegions s_llbc s₁⌝ ∗ adtProjListShr γt R₁ s₁ entry key) ∗
        (⌜LLBC.AdtSpec.EqUpToRegions s_llbc s₂⌝ ∗ adtProjListShr γt R₂ s₂ entry key)) := by
  have hp : adtProjListShr γt Rs s entry key ⊣⊢
      adtProjListShr γt R₁ s₁ entry key ∗ adtProjListShr γt R₂ s₂ entry key :=
    (BI.BigSepL.bigSepL_perm hperm.symm).trans BI.BigSepL.bigSepL_append
  constructor
  · iintro ⟨%heq, Hlist⟩; icases hp.mp $$ Hlist with ⟨H₁, H₂⟩
    isplitl [H₁]; · { isplit; · { ipureintro; exact heq.trans hs₁ }; iexact H₁ }
    isplit; · { ipureintro; exact heq.trans hs₂ }
    iexact H₂
  · iintro ⟨⟨%heq₁, H₁⟩, ⟨_, H₂⟩⟩; isplit; · { ipureintro; exact heq₁.trans hs₁.symm }
    iapply hp.mpr; isplitl [H₁]; · { iexact H₁ }
    iexact H₂

private theorem ProjResShrCore_pair_mismatch' {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] (allowAdt : Bool) (γt : LLBC.ThreadId)
    (R : List LLBCSharp.RegionVar) (shr : ShrList) (τ₀ τ₁ : LLBCSharp.Ty) (v : LLBC.Val)
    (h : ∀ v₀ v₁, v ≠ .pair v₀ v₁) :
    ProjResShrCore (GF := GF) allowAdt γt R shr (.pair τ₀ τ₁) v = iprop(False) := by
  cases v with
  | pair v₀ v₁ => exact absurd rfl (h v₀ v₁)
  | _ => rw [ProjResShrCore]; all_goals first | rfl | (intros; contradiction)

private theorem ProjResShrCore_sum_mismatch' {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] (allowAdt : Bool) (γt : LLBC.ThreadId)
    (R : List LLBCSharp.RegionVar) (shr : ShrList) (τ₀ τ₁ : LLBCSharp.Ty) (v : LLBC.Val)
    (hl : ∀ v₀ t, v ≠ .left v₀ t) (hr : ∀ v₁ t, v ≠ .right v₁ t) :
    ProjResShrCore (GF := GF) allowAdt γt R shr (.sum τ₀ τ₁) v = iprop(False) := by
  cases v with
  | left v₀ t => exact absurd rfl (hl v₀ t)
  | right v₁ t => exact absurd rfl (hr v₁ t)
  | _ => rw [ProjResShrCore]; all_goals first | rfl | (intros; contradiction)

theorem ProjResShrCore_split_merge {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {allowAdt : Bool} {γt : LLBC.ThreadId}
    {Rs R₁ R₂ : List LLBCSharp.RegionVar} {shr : ShrList}
    {τ τ₁ τ₂ : LLBCSharp.Ty} {v_llbc : LLBC.Val}
    (hsplit : LLBCSharp.isProjMaskSplit τ Rs τ₁ R₁ τ₂ R₂ = Bool.true) :
    ProjResShrCore (GF := GF) allowAdt γt Rs shr τ v_llbc ⊣⊢
      ProjResShrCore allowAdt γt R₁ shr τ₁ v_llbc ∗ ProjResShrCore allowAdt γt R₂ shr τ₂ v_llbc := by
  suffices hgen : ∀ (n : Nat) (allowAdt : Bool) (shr : ShrList) (τ τ₁ τ₂ : LLBCSharp.Ty) (v_llbc : LLBC.Val),
      shr.length ≤ n → LLBCSharp.isProjMaskSplit τ Rs τ₁ R₁ τ₂ R₂ = Bool.true →
      ProjResShrCore (GF := GF) allowAdt γt Rs shr τ v_llbc ⊣⊢
        ProjResShrCore allowAdt γt R₁ shr τ₁ v_llbc ∗ ProjResShrCore allowAdt γt R₂ shr τ₂ v_llbc from
    hgen shr.length allowAdt shr τ τ₁ τ₂ v_llbc (Nat.le_refl _) hsplit
  intro n; refine Nat.strongRecOn n (fun n ih_n => ?_); intro allowAdt shr τ
  induction τ generalizing allowAdt shr with
  | bool | int | unit | rawPtr _ | unsafeCell _ =>
    intro _ _ _ _ hsp; obtain ⟨h₁, h₂⟩ := LLBCSharp.isProjMaskSplit_eqUpToRegions hsp; cases h₁; cases h₂
    simp only [ProjResShrCore_bool, ProjResShrCore_int, ProjResShrCore_unit, ProjResShrCore_rawPtr, ProjResShrCore_unsafeCell]
    exact BI.sep_emp.symm
  | refMut ρ τ_in ih =>
    intro _ _ v_llbc hlen hsp
    obtain ⟨_, a₁, _, a₂, rfl, rfl, _, _, hsub⟩ := LLBCSharp.isProjMaskSplit_refMut hsp
    obtain ⟨h₁, h₂⟩ := LLBCSharp.isProjMaskSplit_eqUpToRegions hsub
    rw [ProjResShrCore_refMut, ProjResShrCore_refMut, ProjResShrCore_refMut,
      ← LLBCSharp.Ty.hasRef_eq_of_eqUpToRegions h₁, ← LLBCSharp.Ty.hasRef_eq_of_eqUpToRegions h₂]
    cases τ_in.hasRef
    · simp only [Bool.false_eq_true, ↓reduceIte]; exact BI.sep_emp.symm
    · simp only [↓reduceIte]
      cases v_llbc with
      | borrowMut _ v_in => exact ih Bool.false shr a₁ a₂ v_in hlen hsub
      | _ => exact false_equiv_false_sep_any _
  | ref ρ τ' _ =>
    intro _ _ v_llbc hlen hsp
    obtain ⟨ρ₁, a₁, ρ₂, a₂, rfl, rfl, hρ, hdisj, hsub⟩ := LLBCSharp.isProjMaskSplit_ref hsp
    obtain ⟨h₁, h₂⟩ := LLBCSharp.isProjMaskSplit_eqUpToRegions hsub
    rw [ProjResShrCore_ref, ProjResShrCore_ref, ProjResShrCore_ref,
      ← LLBCSharp.Ty.hasRef_eq_of_eqUpToRegions h₁, ← LLBCSharp.Ty.hasRef_eq_of_eqUpToRegions h₂]
    cases τ'.hasRef
    · simp only [Bool.false_eq_true, ↓reduceIte]
      cases h1 : R₁.contains ρ₁ <;> cases h2 : R₂.contains ρ₂ <;> simp_all
      · exact BI.sep_emp.symm
      · exact BI.emp_sep.symm
      · exact BI.sep_emp.symm
    · simp only [↓reduceIte]
      cases shr with
      | nil => exact false_equiv_false_sep_any _
      | cons x rest =>
        rcases x with ⟨ℓ_pl, q, u_pl⟩
        cases v_llbc with
        | borrowShr ℓ_pl' =>
          have hrec := ih_n rest.length (by simp at hlen; omega) Bool.false rest τ' a₁ a₂ u_pl (Nat.le_refl _) hsub
          dsimp only
          cases h1 : R₁.contains ρ₁ <;> cases h2 : R₂.contains ρ₂
          · simp only [hρ, h1, h2, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
            exact (BI.emp_sep.trans hrec).trans (BI.sep_congr BI.emp_sep.symm BI.emp_sep.symm)
          · simp only [hρ, h1, h2, Bool.false_or, Bool.false_eq_true, ↓reduceIte]; constructor
            · iintro ⟨Hhd, Htl⟩; icases hrec.mp $$ Htl with ⟨Htl₁, Htl₂⟩
              isplitl [Htl₁]; · { isplitl []; · { iempintro }; iexact Htl₁ }
              isplitl [Hhd]; · { iexact Hhd }; iexact Htl₂
            · iintro ⟨⟨_, Htl₁⟩, ⟨Hhd₂, Htl₂⟩⟩; isplitl [Hhd₂]; · { iexact Hhd₂ }
              iapply hrec.mpr; isplitl [Htl₁]; · { iexact Htl₁ }; iexact Htl₂
          · simp only [hρ, h1, h2, Bool.or_false, Bool.false_eq_true, ↓reduceIte]; constructor
            · iintro ⟨Hhd, Htl⟩; icases hrec.mp $$ Htl with ⟨Htl₁, Htl₂⟩
              isplitl [Hhd Htl₁]; · { isplitl [Hhd]; · { iexact Hhd }; iexact Htl₁ }
              isplitl []; · { iempintro }; iexact Htl₂
            · iintro ⟨⟨Hhd₁, Htl₁⟩, ⟨_, Htl₂⟩⟩; isplitl [Hhd₁]; · { iexact Hhd₁ }
              iapply hrec.mpr; isplitl [Htl₁]; · { iexact Htl₁ }; iexact Htl₂
          · rw [h1, h2] at hdisj; cases hdisj
        | _ => exact false_equiv_false_sep_any _
  | pair τ₀ τ₁ ih₀ ih₁ =>
    intro _ _ v_llbc hlen hsp
    obtain ⟨a₁, b₁, a₂, b₂, rfl, rfl, ha, hb⟩ := LLBCSharp.isProjMaskSplit_pair hsp
    obtain ⟨ha₁, ha₂⟩ := LLBCSharp.isProjMaskSplit_eqUpToRegions ha
    cases v_llbc with
    | pair v₀ v₁ =>
      rw [ProjResShrCore_pair, ProjResShrCore_pair, ProjResShrCore_pair]; dsimp only [splitShrFor]
      rw [← splitShrListFor_eq_of_eqUpToRegions _ ha₁ v₀ shr, ← splitShrListFor_eq_of_eqUpToRegions _ ha₂ v₀ shr]
      cases hsp₀ : splitShrListFor (fun x => x.2.2) τ₀ v₀ shr with
      | none => exact false_equiv_false_sep_any _
      | some p =>
        rcases p with ⟨shr₀, shr₁⟩; dsimp only
        have hhapp := splitShrListFor_eq_some_append _ hsp₀
        have hrec₀ := ih₀ allowAdt shr₀ a₁ a₂ v₀ (Nat.le_trans (by rw [← hhapp.1]; simp) hlen) ha
        have hrec₁ := ih₁ allowAdt shr₁ b₁ b₂ v₁ (Nat.le_trans hhapp.2 hlen) hb
        constructor
        · iintro ⟨H₀, H₁⟩; icases hrec₀.mp $$ H₀ with ⟨H₀₁, H₀₂⟩; icases hrec₁.mp $$ H₁ with ⟨H₁₁, H₁₂⟩
          isplitl [H₀₁ H₁₁]; · { isplitl [H₀₁]; · { iexact H₀₁ }; iexact H₁₁ }
          isplitl [H₀₂]; · { iexact H₀₂ }; iexact H₁₂
        · iintro ⟨⟨H₀₁, H₁₁⟩, ⟨H₀₂, H₁₂⟩⟩; isplitl [H₀₁ H₀₂]
          · iapply hrec₀.mpr; isplitl [H₀₁]; · { iexact H₀₁ }; iexact H₀₂
          · iapply hrec₁.mpr; isplitl [H₁₁]; · { iexact H₁₁ }; iexact H₁₂
    | _ =>
      rw [ProjResShrCore_pair_mismatch' _ _ _ _ _ _ _ (fun _ _ he => by cases he),
          ProjResShrCore_pair_mismatch' _ _ _ _ _ _ _ (fun _ _ he => by cases he),
          ProjResShrCore_pair_mismatch' _ _ _ _ _ _ _ (fun _ _ he => by cases he)]
      exact false_equiv_false_sep_any _
  | sum τ₀ τ₁ ih₀ ih₁ =>
    intro _ _ v_llbc hlen hsp
    obtain ⟨a₁, b₁, a₂, b₂, rfl, rfl, ha, hb⟩ := LLBCSharp.isProjMaskSplit_sum hsp
    cases v_llbc with
    | left v₀ _ => rw [ProjResShrCore_sum_left, ProjResShrCore_sum_left, ProjResShrCore_sum_left]; exact ih₀ allowAdt shr a₁ a₂ v₀ hlen ha
    | right v₁ _ => rw [ProjResShrCore_sum_right, ProjResShrCore_sum_right, ProjResShrCore_sum_right]; exact ih₁ allowAdt shr b₁ b₂ v₁ hlen hb
    | _ =>
      rw [ProjResShrCore_sum_mismatch' _ _ _ _ _ _ _ (fun _ _ he => by cases he) (fun _ _ he => by cases he),
          ProjResShrCore_sum_mismatch' _ _ _ _ _ _ _ (fun _ _ he => by cases he) (fun _ _ he => by cases he),
          ProjResShrCore_sum_mismatch' _ _ _ _ _ _ _ (fun _ _ he => by cases he) (fun _ _ he => by cases he)]
      exact false_equiv_false_sep_any _
  | adt s =>
    intro _ _ v_llbc _ hsp
    obtain ⟨h₁, h₂⟩ := LLBCSharp.isProjMaskSplit_eqUpToRegions hsp
    cases h₁ with | @adt _ s₁ hs₁ => cases h₂ with | @adt _ s₂ hs₂ =>
    obtain ⟨_, _, _, _, _, _, _, hperm⟩ := adtShrBackIdxs_split_disj_and_merged hsp
    rw [ProjResShrCore_adt, ProjResShrCore_adt, ProjResShrCore_adt]
    cases allowAdt
    · simp only [Bool.not_false, Bool.true_or, ↓reduceIte]; exact BI.sep_emp.symm
    · simp only [Bool.not_true, Bool.false_or]; have hlen_perm := hperm.length_eq; simp only [List.length_append] at hlen_perm
      have hnes_of₁ : (adtShrBackIdxs R₁ s₁).isEmpty = Bool.false → (adtShrBackIdxs Rs s).isEmpty = Bool.false := fun _ => by
        cases hs_e : (adtShrBackIdxs Rs s).isEmpty
        · rfl
        · cases hx : adtShrBackIdxs R₁ s₁ <;> simp_all
      have hnes_of₂ : (adtShrBackIdxs R₂ s₂).isEmpty = Bool.false → (adtShrBackIdxs Rs s).isEmpty = Bool.false := fun _ => by
        cases hs_e : (adtShrBackIdxs Rs s).isEmpty
        · rfl
        · cases hx : adtShrBackIdxs R₂ s₂ <;> simp_all
      cases he₁ : (adtShrBackIdxs R₁ s₁).isEmpty <;> cases he₂ : (adtShrBackIdxs R₂ s₂).isEmpty
      · simp only [hnes_of₁ he₁, Bool.false_eq_true, ↓reduceIte]
        cases v_llbc with
        | adt => exact adt_eqUpToRegions_equiv hs₁ hs₂ _ _ hperm
        | adtShr => exact adt_eqUpToRegions_equiv hs₁ hs₂ _ _ hperm
        | _ => exact false_equiv_false_sep_any _
      · have hperm₁ : (adtShrBackIdxs R₁ s₁).Perm (adtShrBackIdxs Rs s) := by simpa [List.isEmpty_iff.mp he₂] using hperm
        simp only [hnes_of₁ he₁, Bool.false_eq_true, ↓reduceIte]
        cases v_llbc with
        | adt => exact (adt_eqUpToRegions_single_equiv hs₁ _ _ hperm₁).trans BI.sep_emp.symm
        | adtShr => exact (adt_eqUpToRegions_single_equiv hs₁ _ _ hperm₁).trans BI.sep_emp.symm
        | _ => exact false_equiv_false_sep_any _
      · have hperm₂ : (adtShrBackIdxs R₂ s₂).Perm (adtShrBackIdxs Rs s) := by simpa [List.isEmpty_iff.mp he₁] using hperm
        simp only [hnes_of₂ he₂, Bool.false_eq_true, ↓reduceIte]
        cases v_llbc with
        | adt => exact (adt_eqUpToRegions_single_equiv hs₂ _ _ hperm₂).trans BI.emp_sep.symm
        | adtShr => exact (adt_eqUpToRegions_single_equiv hs₂ _ _ hperm₂).trans BI.emp_sep.symm
        | _ => exact false_equiv_any_sep_false _
      · have hes : (adtShrBackIdxs Rs s).isEmpty = Bool.true := by
          rw [List.isEmpty_iff]; exact List.eq_nil_of_length_eq_zero (by simpa [List.isEmpty_iff.mp he₁, List.isEmpty_iff.mp he₂] using hlen_perm.symm)
        simp only [hes, ↓reduceIte]; exact BI.sep_emp.symm

theorem ProjResShr_split_merge {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {γt : LLBC.ThreadId}
    {Rs R₁ R₂ : List LLBCSharp.RegionVar} {shr : ShrList}
    {τ τ₁ τ₂ : LLBCSharp.Ty} {v_llbc : LLBC.Val}
    (hsplit : LLBCSharp.isProjMaskSplit τ Rs τ₁ R₁ τ₂ R₂ = Bool.true) :
    ProjResShr (GF := GF) γt Rs shr τ v_llbc ⊣⊢
      ProjResShr γt R₁ shr τ₁ v_llbc ∗ ProjResShr γt R₂ shr τ₂ v_llbc :=
  ProjResShrCore_split_merge hsplit

/-! ## Section 3: `ProjResMut_split` and `ProjResMut_merge` -/

/-- Exact compatibility guard for splitting/merging `ProjResMut` across `(R₁, τ₁)` and `(R₂, τ₂)`:
    forbids splitting an outer `.refMut` region in `R₁` while an inner mutable borrow lies in `R₂`
    (or vice versa), matching `splitGB`/`mergeGB`'s `.refMut` rule. -/
def noNestedRefMutSplit (R₁ R₂ : List LLBCSharp.RegionVar) : LLBCSharp.Ty → LLBCSharp.Ty → Bool
  | .pair a₁ b₁, .pair a₂ b₂ | .sum a₁ b₁, .sum a₂ b₂ =>
      noNestedRefMutSplit R₁ R₂ a₁ a₂ && noNestedRefMutSplit R₁ R₂ b₁ b₂
  | .refMut ρ₁ a₁, .refMut ρ₂ a₂ =>
      !(R₁.contains ρ₁ && (LLBCSharp.giveBackDataTy? R₂ a₂).isSome) &&
      !(R₂.contains ρ₂ && (LLBCSharp.giveBackDataTy? R₁ a₁).isSome) &&
      noNestedRefMutSplit R₁ R₂ a₁ a₂
  | _, _ => Bool.true

mutual
private theorem giveBackDataTyList?_none_of_hb (R : List LLBCSharp.RegionVar) :
    ∀ {l : LLBC.TyList}, l.hasBorrows = Bool.false → LLBCSharp.giveBackDataTyList? R l = none
  | .nil, _ => rfl
  | .cons _ _, hb => by
    simp only [LLBC.TyList.hasBorrows, Bool.or_eq_false_iff] at hb
    simp [LLBCSharp.giveBackDataTyList?, giveBackDataTyLLBC?_none_of_hb R hb.1,
      giveBackDataTyList?_none_of_hb R hb.2, LLBCSharp.combinePairBackTy]

private theorem combineAdtBackTys_none_of_hb (R : List LLBCSharp.RegionVar) :
    ∀ {s : LLBC.AdtSpec}, s.hasBorrows = Bool.false → LLBCSharp.combineAdtBackTys R s = none
  | .mk _ _ _ _ _ _ _, hb => by
    simp only [LLBC.AdtSpec.hasBorrows_eq, LLBC.AdtSpec.regionArgs, LLBC.AdtSpec.typeArgs,
      Bool.or_eq_false_iff, Bool.not_eq_false', List.isEmpty_iff] at hb
    simp [LLBCSharp.combineAdtBackTys, hb.1, giveBackDataTyList?_none_of_hb R hb.2,
      LLBCSharp.combinePairBackTy]

private theorem giveBackDataTyLLBC?_none_of_hb (R : List LLBCSharp.RegionVar) :
    ∀ {τ : LLBC.Ty}, τ.hasBorrows = Bool.false → LLBCSharp.giveBackDataTyLLBC? R τ = none
  | .bool, _ | .int, _ | .unit, _ | .rawPtr _, _ => rfl
  | .pair _ _, hb => by
    simp only [LLBC.Ty.hasBorrows, Bool.or_eq_false_iff] at hb
    simp [LLBCSharp.giveBackDataTyLLBC?, giveBackDataTyLLBC?_none_of_hb R hb.1,
      giveBackDataTyLLBC?_none_of_hb R hb.2, LLBCSharp.combinePairBackTy]
  | .sum _ _, hb => by
    simp only [LLBC.Ty.hasBorrows, Bool.or_eq_false_iff] at hb
    simp [LLBCSharp.giveBackDataTyLLBC?, giveBackDataTyLLBC?_none_of_hb R hb.1,
      giveBackDataTyLLBC?_none_of_hb R hb.2]
  | .ref _ _, hb | .refMut _ _, hb => by simp [LLBC.Ty.hasBorrows] at hb
  | .unsafeCell _, _ => by simp [LLBCSharp.giveBackDataTyLLBC?]
  | .adt _, hb => combineAdtBackTys_none_of_hb R hb
end

private theorem giveBackDataTy?_none_of_hasBorrows_false (R : List LLBCSharp.RegionVar) :
    ∀ {τ : LLBCSharp.Ty}, τ.hasBorrows = Bool.false → LLBCSharp.giveBackDataTy? R τ = none
  | .bool, _ | .int, _ | .unit, _ | .rawPtr _, _ | .unsafeCell _, _ | .ref _ _, _ => rfl
  | .refMut _ _, h => by simp [LLBCSharp.Ty.hasBorrows] at h
  | .pair _ _, h => by
    simp only [LLBCSharp.Ty.hasBorrows, Bool.or_eq_false_iff] at h
    simp [LLBCSharp.giveBackDataTy?, giveBackDataTy?_none_of_hasBorrows_false R h.1,
      giveBackDataTy?_none_of_hasBorrows_false R h.2, LLBCSharp.combinePairBackTy]
  | .sum _ _, h => by
    simp only [LLBCSharp.Ty.hasBorrows, Bool.or_eq_false_iff] at h
    simp [LLBCSharp.giveBackDataTy?, giveBackDataTy?_none_of_hasBorrows_false R h.1,
      giveBackDataTy?_none_of_hasBorrows_false R h.2]
  | .adt _, h => combineAdtBackTys_none_of_hb R h

private theorem noNestedRefMutSplit_of_hasBorrows_false (R₁ R₂ : List LLBCSharp.RegionVar) :
    ∀ {τ τ₁ τ₂ : LLBCSharp.Ty}, τ.hasBorrows = Bool.false →
      LLBCSharp.EqUpToRegions τ τ₁ → LLBCSharp.EqUpToRegions τ τ₂ →
      noNestedRefMutSplit R₁ R₂ τ₁ τ₂ = Bool.true
  | .pair _ _, _, _, hb, .pair ha₁ hb₁, .pair ha₂ hb₂
  | .sum _ _, _, _, hb, .sum ha₁ hb₁, .sum ha₂ hb₂ => by
    simp only [LLBCSharp.Ty.hasBorrows, Bool.or_eq_false_iff] at hb
    simp [noNestedRefMutSplit, noNestedRefMutSplit_of_hasBorrows_false R₁ R₂ hb.1 ha₁ ha₂,
      noNestedRefMutSplit_of_hasBorrows_false R₁ R₂ hb.2 hb₁ hb₂]
  | .refMut _ _, _, _, hb, _, _ => by simp [LLBCSharp.Ty.hasBorrows] at hb
  | .bool, .bool, .bool, _, _, _ | .int, .int, .int, _, _, _ | .unit, .unit, .unit, _, _, _
  | .rawPtr _, .rawPtr _, .rawPtr _, _, _, _ | .unsafeCell _, .unsafeCell _, .unsafeCell _, _, _, _
  | .ref _ _, .ref _ _, .ref _ _, _, _, _ | .adt _, .adt _, .adt _, _, _, _ => rfl

mutual
private theorem llbcList_hasBorrows_eq :
    ∀ {l₁ l₂ : LLBC.TyList}, LLBC.TyList.EqUpToRegions l₁ l₂ → l₁.hasBorrows = l₂.hasBorrows
  | .nil, .nil, _ => rfl
  | .cons _ _, .cons _ _, .cons hd tl => by
    simp [LLBC.TyList.hasBorrows, llbc_hasBorrows_eq hd, llbcList_hasBorrows_eq tl]

private theorem llbcAdt_hasBorrows_eq :
    ∀ {s₁ s₂ : LLBC.AdtSpec}, LLBC.AdtSpec.EqUpToRegions s₁ s₂ → s₁.hasBorrows = s₂.hasBorrows
  | .mk _ _ _ _ _ a _, .mk _ _ _ _ _ b _, .mk hlen hargs => by
    simp only [LLBC.AdtSpec.hasBorrows_eq, LLBC.AdtSpec.regionArgs, LLBC.AdtSpec.typeArgs]
    have hre : a.isEmpty = b.isEmpty := by cases a <;> cases b <;> simp at hlen ⊢
    rw [hre, llbcList_hasBorrows_eq hargs]

private theorem llbc_hasBorrows_eq :
    ∀ {τ₁ τ₂ : LLBC.Ty}, LLBC.Ty.EqUpToRegions τ₁ τ₂ → τ₁.hasBorrows = τ₂.hasBorrows
  | .bool, .bool, _ | .int, .int, _ | .unit, .unit, _
  | .rawPtr _, .rawPtr _, _ | .ref _ _, .ref _ _, _ | .refMut _ _, .refMut _ _, _ => rfl
  | .pair _ _, .pair _ _, .pair h0 h1 | .sum _ _, .sum _ _, .sum h0 h1 => by
    simp [LLBC.Ty.hasBorrows, llbc_hasBorrows_eq h0, llbc_hasBorrows_eq h1]
  | .unsafeCell _, .unsafeCell _, .unsafeCell h0 => by
    simp [LLBC.Ty.hasBorrows, llbc_hasBorrows_eq h0]
  | .adt _, .adt _, .adt ha => llbcAdt_hasBorrows_eq ha
end

private theorem sharp_hasBorrows_eq_of_eqUpToRegions' :
    ∀ {τ₁ τ₂ : LLBCSharp.Ty}, LLBCSharp.EqUpToRegions τ₁ τ₂ → τ₁.hasBorrows = τ₂.hasBorrows
  | .bool, .bool, _ | .int, .int, _ | .unit, .unit, _
  | .rawPtr _, .rawPtr _, _ | .ref _ _, .ref _ _, _ | .refMut _ _, .refMut _ _, _ => rfl
  | .pair _ _, .pair _ _, .pair h₀ h₁ | .sum _ _, .sum _ _, .sum h₀ h₁ => by
    simp [LLBCSharp.Ty.hasBorrows, sharp_hasBorrows_eq_of_eqUpToRegions' h₀,
      sharp_hasBorrows_eq_of_eqUpToRegions' h₁]
  | .unsafeCell _, .unsafeCell _, .unsafeCell h₀ => by
    simp [LLBCSharp.Ty.hasBorrows, sharp_hasBorrows_eq_of_eqUpToRegions' h₀]
  | .adt _, .adt _, .adt ha => llbcAdt_hasBorrows_eq ha

theorem noNestedRefMutSplit_of_flatMut {τ τ₁ τ₂ : LLBCSharp.Ty}
    {R₁ R₂ : List LLBCSharp.RegionVar}
    (hflat : τ.flatMut = Bool.true)
    (h₁ : LLBCSharp.EqUpToRegions τ τ₁) (h₂ : LLBCSharp.EqUpToRegions τ τ₂) :
    noNestedRefMutSplit R₁ R₂ τ₁ τ₂ = Bool.true := by
  induction τ generalizing τ₁ τ₂ with
  | bool | int | unit | rawPtr _ | unsafeCell _ | ref _ _ | adt _ => cases h₁ <;> cases h₂ <;> rfl
  | pair _ _ iha ihb =>
    cases h₁ with | pair ha₁ hb₁ => cases h₂ with | pair ha₂ hb₂ =>
    simp only [LLBCSharp.Ty.flatMut, Bool.and_eq_true] at hflat
    simp [noNestedRefMutSplit, iha hflat.1 ha₁ ha₂, ihb hflat.2 hb₁ hb₂]
  | sum _ _ iha ihb =>
    cases h₁ with | sum ha₁ hb₁ => cases h₂ with | sum ha₂ hb₂ =>
    simp only [LLBCSharp.Ty.flatMut, Bool.and_eq_true] at hflat
    simp [noNestedRefMutSplit, iha hflat.1 ha₁ ha₂, ihb hflat.2 hb₁ hb₂]
  | refMut _ _ =>
    cases h₁ with | refMut _ _ ha₁ => cases h₂ with | refMut _ _ ha₂ =>
    simp only [LLBCSharp.Ty.flatMut, Bool.not_eq_true'] at hflat
    simp [noNestedRefMutSplit,
      giveBackDataTy?_none_of_hasBorrows_false R₁ ((sharp_hasBorrows_eq_of_eqUpToRegions' ha₁).symm.trans hflat),
      giveBackDataTy?_none_of_hasBorrows_false R₂ ((sharp_hasBorrows_eq_of_eqUpToRegions' ha₂).symm.trans hflat),
      noNestedRefMutSplit_of_hasBorrows_false R₁ R₂ hflat ha₁ ha₂]

private theorem sharp_sizeof_eq :
    ∀ {τ₁ τ₂ : LLBCSharp.Ty}, LLBCSharp.EqUpToRegions τ₁ τ₂ → τ₁.sizeof = τ₂.sizeof
  | .bool, .bool, _ | .int, .int, _ | .unit, .unit, _
  | .rawPtr _, .rawPtr _, _ | .ref _ _, .ref _ _, _ | .refMut _ _, .refMut _ _, _ => rfl
  | .pair _ _, .pair _ _, .pair h₀ h₁ | .sum _ _, .sum _ _, .sum h₀ h₁ => by
    simp [LLBCSharp.Ty.sizeof, sharp_sizeof_eq h₀, sharp_sizeof_eq h₁]
  | .unsafeCell _, .unsafeCell _, .unsafeCell h₀ => by simp [LLBCSharp.Ty.sizeof, sharp_sizeof_eq h₀]
  | .adt _, .adt _, .adt ha => ha.sizeof_eq

mutual
private theorem llbcList_noReg_of_hb_false :
    ∀ {l : LLBC.TyList}, l.hasBorrows = Bool.false →
      LLBCSharp.llbcTyListNoRawPtrRegions l = Bool.true → LLBCSharp.llbcListHasNoRegions l = Bool.true
  | .nil, _, _ => rfl
  | .cons _ _, hb, hnr => by
    simp only [LLBC.TyList.hasBorrows, Bool.or_eq_false_iff] at hb
    simp only [LLBCSharp.llbcTyListNoRawPtrRegions, LLBCSharp.llbcListHasNoRegions, Bool.and_eq_true] at hnr ⊢
    exact ⟨llbc_noReg_of_hb_false hb.1 hnr.1, llbcList_noReg_of_hb_false hb.2 hnr.2⟩

private theorem llbcAdt_noReg_of_hb_false :
    ∀ {s : LLBC.AdtSpec}, s.hasBorrows = Bool.false →
      LLBCSharp.adtSpecNoRawPtrRegions s = Bool.true → LLBCSharp.llbcAdtHasNoRegions s = Bool.true
  | .mk _ _ _ _ _ _ _, hb, hnr => by
    simp only [LLBC.AdtSpec.hasBorrows_eq, LLBC.AdtSpec.regionArgs, LLBC.AdtSpec.typeArgs,
      Bool.or_eq_false_iff, Bool.not_eq_false'] at hb
    simp only [LLBCSharp.llbcAdtHasNoRegions, Bool.and_eq_true]
    exact ⟨hb.1, llbcList_noReg_of_hb_false hb.2 hnr⟩

private theorem llbc_noReg_of_hb_false :
    ∀ {τ : LLBC.Ty}, τ.hasBorrows = Bool.false →
      LLBCSharp.llbcTyNoRawPtrRegions τ = Bool.true → LLBCSharp.llbcHasNoRegions τ = Bool.true
  | .bool, _, _ | .int, _, _ | .unit, _, _ => rfl
  | .pair _ _, hb, hnr | .sum _ _, hb, hnr => by
    simp only [LLBC.Ty.hasBorrows, Bool.or_eq_false_iff] at hb
    simp only [LLBCSharp.llbcTyNoRawPtrRegions, LLBCSharp.llbcHasNoRegions, Bool.and_eq_true] at hnr ⊢
    exact ⟨llbc_noReg_of_hb_false hb.1 hnr.1, llbc_noReg_of_hb_false hb.2 hnr.2⟩
  | .ref _ _, hb, _ | .refMut _ _, hb, _ => by simp [LLBC.Ty.hasBorrows] at hb
  | .rawPtr _, _, hnr => hnr
  | .unsafeCell a, hb, hnr => llbc_noReg_of_hb_false (τ := a) hb hnr
  | .adt _, hb, hnr => llbcAdt_noReg_of_hb_false hb hnr
end

private theorem sharp_noReg_of_hb_false :
    ∀ {τ : LLBCSharp.Ty}, τ.hasBorrows = Bool.false →
      τ.noRawPtrRegions = Bool.true → τ.hasNoRegions = Bool.true
  | .bool, _, _ | .int, _, _ | .unit, _, _ => rfl
  | .pair _ _, hb, hnr | .sum _ _, hb, hnr => by
    simp only [LLBCSharp.Ty.hasBorrows, Bool.or_eq_false_iff] at hb
    simp only [LLBCSharp.Ty.noRawPtrRegions, LLBCSharp.Ty.hasNoRegions, Bool.and_eq_true] at hnr ⊢
    exact ⟨sharp_noReg_of_hb_false hb.1 hnr.1, sharp_noReg_of_hb_false hb.2 hnr.2⟩
  | .ref _ _, hb, _ | .refMut _ _, hb, _ => by simp [LLBCSharp.Ty.hasBorrows] at hb
  | .rawPtr _, _, hnr => hnr
  | .unsafeCell a, hb, hnr => sharp_noReg_of_hb_false (τ := a) hb hnr
  | .adt _, hb, hnr => llbcAdt_noReg_of_hb_false hb hnr

mutual
private theorem llbcList_eq_of_noReg :
    ∀ {l₁ l₂ : LLBC.TyList}, LLBCSharp.llbcListHasNoRegions l₁ = Bool.true →
      LLBC.TyList.EqUpToRegions l₁ l₂ → l₁ = l₂
  | .nil, .nil, _, _ => rfl
  | .cons _ _, .cons _ _, hnr, .cons hd tl => by
    simp only [LLBCSharp.llbcListHasNoRegions, Bool.and_eq_true] at hnr
    rw [llbc_eq_of_noReg hnr.1 hd, llbcList_eq_of_noReg hnr.2 tl]

private theorem llbcAdt_eq_of_noReg :
    ∀ {s₁ s₂ : LLBC.AdtSpec}, LLBCSharp.llbcAdtHasNoRegions s₁ = Bool.true →
      LLBC.AdtSpec.EqUpToRegions s₁ s₂ → s₁ = s₂
  | .mk _ _ _ _ _ rs _, .mk _ _ _ _ _ rs' _, hnr, .mk hlen hargs => by
    simp only [LLBCSharp.llbcAdtHasNoRegions, Bool.and_eq_true, List.isEmpty_iff] at hnr
    have h1 : rs = [] := hnr.1
    have h2 : rs' = [] := List.eq_nil_of_length_eq_zero (by rw [← hlen, h1]; rfl)
    subst h1; subst h2; rw [llbcList_eq_of_noReg hnr.2 hargs]

private theorem llbc_eq_of_noReg :
    ∀ {τ₁ τ₂ : LLBC.Ty}, LLBCSharp.llbcHasNoRegions τ₁ = Bool.true →
      LLBC.Ty.EqUpToRegions τ₁ τ₂ → τ₁ = τ₂
  | .bool, .bool, _, _ | .int, .int, _, _ | .unit, .unit, _, _ => rfl
  | .pair _ _, .pair _ _, hnr, .pair h0 h1 | .sum _ _, .sum _ _, hnr, .sum h0 h1 => by
    simp only [LLBCSharp.llbcHasNoRegions, Bool.and_eq_true] at hnr
    rw [llbc_eq_of_noReg hnr.1 h0, llbc_eq_of_noReg hnr.2 h1]
  | .ref _ _, _, hnr, _ | .refMut _ _, _, hnr, _ => by simp [LLBCSharp.llbcHasNoRegions] at hnr
  | .rawPtr a, .rawPtr b, hnr, .rawPtr h0 | .unsafeCell a, .unsafeCell b, hnr, .unsafeCell h0 => by
    rw [llbc_eq_of_noReg (τ₁ := a) (τ₂ := b) hnr h0]
  | .adt _, .adt _, hnr, .adt ha => by rw [llbcAdt_eq_of_noReg hnr ha]
end

private theorem sharp_eq_of_noReg :
    ∀ {τ₁ τ₂ : LLBCSharp.Ty}, τ₁.hasNoRegions = Bool.true →
      LLBCSharp.EqUpToRegions τ₁ τ₂ → τ₁ = τ₂
  | .bool, .bool, _, _ | .int, .int, _, _ | .unit, .unit, _, _ => rfl
  | .pair _ _, .pair _ _, hnr, .pair h0 h1 | .sum _ _, .sum _ _, hnr, .sum h0 h1 => by
    simp only [LLBCSharp.Ty.hasNoRegions, Bool.and_eq_true] at hnr
    rw [sharp_eq_of_noReg hnr.1 h0, sharp_eq_of_noReg hnr.2 h1]
  | .ref _ _, _, hnr, _ | .refMut _ _, _, hnr, _ => by simp [LLBCSharp.Ty.hasNoRegions] at hnr
  | .rawPtr a, .rawPtr b, hnr, .rawPtr h0 | .unsafeCell a, .unsafeCell b, hnr, .unsafeCell h0 => by
    rw [sharp_eq_of_noReg (τ₁ := a) (τ₂ := b) hnr h0]
  | .adt _, .adt _, hnr, .adt ha => by rw [llbcAdt_eq_of_noReg hnr ha]

private theorem llbcAdt_eq_of_hb_false {s₁ s₂ : LLBC.AdtSpec}
    (hb : s₁.hasBorrows = Bool.false) (hnr : LLBCSharp.adtSpecNoRawPtrRegions s₁ = Bool.true) :
    LLBC.AdtSpec.EqUpToRegions s₁ s₂ → s₁ = s₂ :=
  llbcAdt_eq_of_noReg (llbcAdt_noReg_of_hb_false hb hnr)

private theorem sharp_eq_of_hb_false {τ₁ τ₂ : LLBCSharp.Ty}
    (hb : τ₁.hasBorrows = Bool.false) (hnr : τ₁.noRawPtrRegions = Bool.true) :
    LLBCSharp.EqUpToRegions τ₁ τ₂ → τ₁ = τ₂ :=
  sharp_eq_of_noReg (sharp_noReg_of_hb_false hb hnr)

mutual
private theorem llbcList_noRawPtr_of_eq :
    ∀ {l₁ l₂ : LLBC.TyList}, LLBCSharp.llbcTyListNoRawPtrRegions l₁ = Bool.true →
      LLBC.TyList.EqUpToRegions l₁ l₂ → LLBCSharp.llbcTyListNoRawPtrRegions l₂ = Bool.true
  | .nil, .nil, _, _ => rfl
  | .cons _ _, .cons _ _, hnr, .cons hd tl => by
    simp only [LLBCSharp.llbcTyListNoRawPtrRegions, Bool.and_eq_true] at hnr ⊢
    exact ⟨llbc_noRawPtr_of_eq hnr.1 hd, llbcList_noRawPtr_of_eq hnr.2 tl⟩

private theorem llbc_noRawPtr_of_eq :
    ∀ {τ₁ τ₂ : LLBC.Ty}, LLBCSharp.llbcTyNoRawPtrRegions τ₁ = Bool.true →
      LLBC.Ty.EqUpToRegions τ₁ τ₂ → LLBCSharp.llbcTyNoRawPtrRegions τ₂ = Bool.true
  | .bool, .bool, _, _ | .int, .int, _, _ | .unit, .unit, _, _ => rfl
  | .pair _ _, .pair _ _, hnr, .pair h0 h1 | .sum _ _, .sum _ _, hnr, .sum h0 h1 => by
    simp only [LLBCSharp.llbcTyNoRawPtrRegions, Bool.and_eq_true] at hnr ⊢
    exact ⟨llbc_noRawPtr_of_eq hnr.1 h0, llbc_noRawPtr_of_eq hnr.2 h1⟩
  | .ref _ a, .ref _ b, hnr, .ref _ _ h0
  | .refMut _ a, .refMut _ b, hnr, .refMut _ _ h0
  | .unsafeCell a, .unsafeCell b, hnr, .unsafeCell h0 => llbc_noRawPtr_of_eq (τ₁ := a) (τ₂ := b) hnr h0
  | .rawPtr _, .rawPtr _, hnr, .rawPtr h0 => by rw [← llbc_eq_of_noReg hnr h0]; exact hnr
  | .adt _, .adt _, hnr, .adt (.mk _ hargs) => llbcList_noRawPtr_of_eq hnr hargs
end

private theorem sharp_noRawPtr_of_eq :
    ∀ {τ₁ τ₂ : LLBCSharp.Ty}, τ₁.noRawPtrRegions = Bool.true →
      LLBCSharp.EqUpToRegions τ₁ τ₂ → τ₂.noRawPtrRegions = Bool.true
  | .bool, .bool, _, _ | .int, .int, _, _ | .unit, .unit, _, _ => rfl
  | .pair _ _, .pair _ _, hnr, .pair h0 h1 | .sum _ _, .sum _ _, hnr, .sum h0 h1 => by
    simp only [LLBCSharp.Ty.noRawPtrRegions, Bool.and_eq_true] at hnr ⊢
    exact ⟨sharp_noRawPtr_of_eq hnr.1 h0, sharp_noRawPtr_of_eq hnr.2 h1⟩
  | .ref _ a, .ref _ b, hnr, .ref _ _ h0
  | .refMut _ a, .refMut _ b, hnr, .refMut _ _ h0
  | .unsafeCell a, .unsafeCell b, hnr, .unsafeCell h0 => sharp_noRawPtr_of_eq (τ₁ := a) (τ₂ := b) hnr h0
  | .rawPtr _, .rawPtr _, hnr, .rawPtr h0 => by rw [← sharp_eq_of_noReg hnr h0]; exact hnr
  | .adt _, .adt _, hnr, .adt (.mk _ hargs) => llbcList_noRawPtr_of_eq hnr hargs

private theorem symTyMatchesOwn_of_eqUpToRegions {τ₁ τ₂ : LLBCSharp.Ty} {v : LLBC.Val} {hv : DataVal}
    (heq : LLBCSharp.EqUpToRegions τ₁ τ₂) (hnr : τ₁.noRawPtrRegions = Bool.true)
    (hm : SymTyMatchesOwn τ₁ v hv) : SymTyMatchesOwn τ₂ v hv := by
  induction hm generalizing τ₂ with
  | bool b => cases heq; exact .bool b
  | int n => cases heq; exact .int n
  | unit => cases heq; exact .unit
  | rawPtr bi off _ => cases heq with | rawPtr => exact .rawPtr bi off _
  | unsafeCell hsz hlen fnb =>
    cases heq with | unsafeCell h₀ =>
    exact .unsafeCell (hsz.trans (sharp_sizeof_eq h₀)) (hlen.trans (sharp_sizeof_eq h₀)) fun hnb => by
      have hnb₁ := (sharp_hasBorrows_eq_of_eqUpToRegions' h₀).trans hnb
      have hteq := sharp_eq_of_hb_false hnb₁ hnr h₀; subst hteq; exact fnb hnb₁
  | adt heq_s hmv hlen fnb =>
    cases heq with | adt ha =>
    rw [ha.name_eq]
    exact .adt (heq_s.trans ha) hmv hlen fun hnb => by
      have hnb₁ := (llbcAdt_hasBorrows_eq ha).trans hnb
      have hseq := llbcAdt_eq_of_hb_false hnb₁ hnr ha; subst hseq; exact fnb hnb₁
  | ref ht =>
    cases heq with | ref _ _ h₀ => exact .ref (LLBCSharp.eraseTyData_eq_of_eqUpToRegions h₀ ▸ ht)
  | refMut his ho hns hsz ht fplain _ ih_bor =>
    cases heq with | refMut _ _ h₀ =>
    exact .refMut his ho hns (hsz.trans (sharp_sizeof_eq h₀))
      (LLBCSharp.eraseTyData_eq_of_eqUpToRegions h₀ ▸ ht)
      (fun hnb => by
        have hnb₁ := (sharp_hasBorrows_eq_of_eqUpToRegions' h₀).trans hnb
        have hteq := sharp_eq_of_hb_false hnb₁ hnr h₀; subst hteq; exact fplain hnb₁)
      (fun hbor => ih_bor ((sharp_hasBorrows_eq_of_eqUpToRegions' h₀).trans hbor) h₀ hnr)
  | pair _ _ ih₀ ih₁ =>
    cases heq with | pair h₀ h₁ =>
    simp only [LLBCSharp.Ty.noRawPtrRegions, Bool.and_eq_true] at hnr
    exact .pair (ih₀ h₀ hnr.1) (ih₁ h₁ hnr.2)
  | left _ hsz₁ ih =>
    cases heq with | sum h₀ h₁ =>
    simp only [LLBCSharp.Ty.noRawPtrRegions, Bool.and_eq_true] at hnr
    exact .left (ih h₀ hnr.1) (hsz₁.trans (sharp_sizeof_eq h₁))
  | right _ hsz₀ ih =>
    cases heq with | sum h₀ h₁ =>
    simp only [LLBCSharp.Ty.noRawPtrRegions, Bool.and_eq_true] at hnr
    exact .right (ih h₁ hnr.2) (hsz₀.trans (sharp_sizeof_eq h₀))

private theorem symTyMatchesShr_of_eqUpToRegions {τ₁ τ₂ : LLBCSharp.Ty} {v : LLBC.Val} {hv : DataVal}
    (heq : LLBCSharp.EqUpToRegions τ₁ τ₂) (hnr : τ₁.noRawPtrRegions = Bool.true)
    (hm : SymTyMatchesShr τ₁ v hv) : SymTyMatchesShr τ₂ v hv := by
  induction hm generalizing τ₂ with
  | bool b => cases heq; exact .bool b
  | int n => cases heq; exact .int n
  | unit => cases heq; exact .unit
  | rawPtr bi off _ => cases heq with | rawPtr => exact .rawPtr bi off _
  | unsafeCell hsz fnb =>
    cases heq with | unsafeCell h₀ =>
    exact .unsafeCell (hsz.trans (sharp_sizeof_eq h₀)) fun hnb => by
      have hnb₁ := (sharp_hasBorrows_eq_of_eqUpToRegions' h₀).trans hnb
      have hteq := sharp_eq_of_hb_false hnb₁ hnr h₀; subst hteq; exact fnb hnb₁
  | adt heq_s hmv fnb =>
    cases heq with | adt ha =>
    rw [ha.name_eq]
    exact .adt (heq_s.trans ha) hmv fun hnb => by
      have hnb₁ := (llbcAdt_hasBorrows_eq ha).trans hnb
      have hseq := llbcAdt_eq_of_hb_false hnb₁ hnr ha; subst hseq; exact fnb hnb₁
  | ref ht =>
    cases heq with | ref _ _ h₀ => exact .ref (LLBCSharp.eraseTyData_eq_of_eqUpToRegions h₀ ▸ ht)
  | refMut his ho hns hsz ht fplain _ ih_bor =>
    cases heq with | refMut _ _ h₀ =>
    exact .refMut his ho hns (hsz.trans (sharp_sizeof_eq h₀))
      (LLBCSharp.eraseTyData_eq_of_eqUpToRegions h₀ ▸ ht)
      (fun hnb => by
        have hnb₁ := (sharp_hasBorrows_eq_of_eqUpToRegions' h₀).trans hnb
        have hteq := sharp_eq_of_hb_false hnb₁ hnr h₀; subst hteq; exact fplain hnb₁)
      (fun hbor => ih_bor ((sharp_hasBorrows_eq_of_eqUpToRegions' h₀).trans hbor) h₀ hnr)
  | pair _ _ ih₀ ih₁ =>
    cases heq with | pair h₀ h₁ =>
    simp only [LLBCSharp.Ty.noRawPtrRegions, Bool.and_eq_true] at hnr
    exact .pair (ih₀ h₀ hnr.1) (ih₁ h₁ hnr.2)
  | left _ hsz₁ ih =>
    cases heq with | sum h₀ h₁ =>
    simp only [LLBCSharp.Ty.noRawPtrRegions, Bool.and_eq_true] at hnr
    exact .left (ih h₀ hnr.1) (hsz₁.trans (sharp_sizeof_eq h₁))
  | right _ hsz₀ ih =>
    cases heq with | sum h₀ h₁ =>
    simp only [LLBCSharp.Ty.noRawPtrRegions, Bool.and_eq_true] at hnr
    exact .right (ih h₁ hnr.2) (hsz₀.trans (sharp_sizeof_eq h₀))

private theorem symShrTokMatch_symShrLeaves_of_eq_shr
    {τ₁ τ₂ : LLBCSharp.Ty} {v : LLBC.Val} {hv : DataVal} {shr : ShrList}
    (heq : LLBCSharp.EqUpToRegions τ₁ τ₂) (hnr : τ₁.noRawPtrRegions = Bool.true)
    (hm : SymTyMatchesShr τ₁ v hv)
    (hsm : SymShrTokMatch shr (symShrLeaves τ₁ v hv)) :
    SymShrTokMatch shr (symShrLeaves τ₂ v hv) := by
  suffices hgen : ∀ (n : Nat) (τ₁ τ₂ : LLBCSharp.Ty) (v : LLBC.Val) (hv : DataVal) (shr : ShrList),
      shr.length ≤ n → LLBCSharp.EqUpToRegions τ₁ τ₂ → τ₁.noRawPtrRegions = Bool.true →
      SymTyMatchesShr τ₁ v hv → SymShrTokMatch shr (symShrLeaves τ₁ v hv) →
      SymShrTokMatch shr (symShrLeaves τ₂ v hv) from
    hgen shr.length τ₁ τ₂ v hv shr (Nat.le_refl _) heq hnr hm hsm
  intro n
  refine Nat.strongRecOn n (fun n ih_n τ₁ τ₂ v hv shr hlen heq hnr hm hsm => ?_)
  induction hm generalizing τ₂ shr hlen with
  | bool _ | int _ | unit | rawPtr _ _ _ | unsafeCell _ _ | adt _ _ _ => cases heq; exact hsm
  | @ref _ τ_in₁ ℓ hv' ht =>
    cases heq with | @ref _ _ _ τ_in₂ h₀ =>
    dsimp only [symShrLeaves] at hsm ⊢
    cases shr with
    | nil => simp at hsm
    | cons x rest =>
      rw [SymShrTokMatch_cons_cons] at hsm ⊢
      rcases hsm with ⟨rfl, hshr_eq, hsz, htail⟩
      refine ⟨rfl, symTyMatchesShr_of_eqUpToRegions h₀ hnr hshr_eq, hsz.trans (sharp_sizeof_eq h₀), ?_⟩
      have hhr_eq := LLBCSharp.Ty.hasRef_eq_of_eqUpToRegions h₀
      cases hhr : τ_in₁.hasRef
      · simp only [hhr, ← hhr_eq, Bool.false_eq_true, ↓reduceIte] at htail ⊢; exact htail
      · simp only [hhr, ← hhr_eq, ↓reduceIte] at htail ⊢
        cases hsp : splitShrFor τ_in₁ x.2.2 rest with
        | none => rw [hsp] at htail; cases htail
        | some p =>
          rcases p with ⟨shr_sub, shr_after⟩
          rw [hsp] at htail; dsimp only at htail
          have hsp₂ : splitShrFor τ_in₂ x.2.2 rest = some (shr_sub, shr_after) := by
            dsimp only [splitShrFor] at hsp ⊢; rw [← splitShrListFor_eq_of_eqUpToRegions _ h₀]; exact hsp
          rw [hsp₂]; dsimp only
          have hsub_len : shr_sub.length < n := by
            have happ := (splitShrListFor_eq_some_append _ hsp).1
            have hle : shr_sub.length ≤ rest.length := by rw [← happ]; simp
            simp only [List.length_cons] at hlen; omega
          exact ⟨ih_n shr_sub.length hsub_len τ_in₁ τ_in₂ x.2.2 hv' shr_sub (Nat.le_refl _)
            h₀ hnr hshr_eq htail.1, htail.2⟩
  | @refMut _ τ_in₁ _ u_in hv' _ _ _ _ _ _ _ ih_bor =>
    cases heq with | @refMut _ _ _ τ_in₂ h₀ =>
    dsimp only [symShrLeaves] at hsm ⊢
    have hhr_eq := LLBCSharp.Ty.hasRef_eq_of_eqUpToRegions h₀
    cases hhr : τ_in₁.hasRef
    · simp only [hhr, ← hhr_eq, Bool.false_eq_true, ↓reduceIte] at hsm ⊢; exact hsm
    · simp only [hhr, ← hhr_eq, ↓reduceIte] at hsm ⊢
      exact ih_bor (LLBCSharp.Ty.hasBorrows_of_hasRef hhr) _ shr hlen h₀ hnr hsm
  | pair _ _ ih₀ ih₁ =>
    cases heq with | pair h₀ h₁ =>
    simp only [LLBCSharp.Ty.noRawPtrRegions, Bool.and_eq_true] at hnr
    dsimp only [symShrLeaves] at hsm ⊢
    obtain ⟨s₀, s₁, rfl, hs₀, hs₁⟩ := symShrTokMatch_append_iff.mp hsm
    exact SymShrTokMatch.append (ih₀ _ s₀ (by simp at hlen; omega) h₀ hnr.1 hs₀)
      (ih₁ _ s₁ (by simp at hlen; omega) h₁ hnr.2 hs₁)
  | left _ _ ih =>
    cases heq with | sum h₀ _ =>
    simp only [LLBCSharp.Ty.noRawPtrRegions, Bool.and_eq_true] at hnr; exact ih _ shr hlen h₀ hnr.1 hsm
  | right _ _ ih =>
    cases heq with | sum _ h₁ =>
    simp only [LLBCSharp.Ty.noRawPtrRegions, Bool.and_eq_true] at hnr; exact ih _ shr hlen h₁ hnr.2 hsm

private theorem symShrTokMatch_symShrLeaves_of_eq_own
    {τ₁ τ₂ : LLBCSharp.Ty} {v : LLBC.Val} {hv : DataVal} {shr : ShrList}
    (heq : LLBCSharp.EqUpToRegions τ₁ τ₂) (hnr : τ₁.noRawPtrRegions = Bool.true)
    (hm : SymTyMatchesOwn τ₁ v hv)
    (hsm : SymShrTokMatch shr (symShrLeaves τ₁ v hv)) :
    SymShrTokMatch shr (symShrLeaves τ₂ v hv) := by
  induction hm generalizing τ₂ shr with
  | bool _ | int _ | unit | rawPtr _ _ _ | unsafeCell _ _ _ | adt _ _ _ _ => cases heq; exact hsm
  | ref ht => exact symShrTokMatch_symShrLeaves_of_eq_shr heq hnr (.ref ht) hsm
  | @refMut _ τ_in₁ _ v_in hv' _ _ _ _ _ _ _ ih_bor =>
    cases heq with | @refMut _ _ _ τ_in₂ h₀ =>
    dsimp only [symShrLeaves] at hsm ⊢
    have hhr_eq := LLBCSharp.Ty.hasRef_eq_of_eqUpToRegions h₀
    cases hhr : τ_in₁.hasRef
    · simp only [hhr, ← hhr_eq, Bool.false_eq_true, ↓reduceIte] at hsm ⊢; exact hsm
    · simp only [hhr, ← hhr_eq, ↓reduceIte] at hsm ⊢
      exact ih_bor (LLBCSharp.Ty.hasBorrows_of_hasRef hhr) h₀ hnr hsm
  | pair _ _ ih₀ ih₁ =>
    cases heq with | pair h₀ h₁ =>
    simp only [LLBCSharp.Ty.noRawPtrRegions, Bool.and_eq_true] at hnr
    dsimp only [symShrLeaves] at hsm ⊢
    obtain ⟨s₀, s₁, rfl, hs₀, hs₁⟩ := symShrTokMatch_append_iff.mp hsm
    exact SymShrTokMatch.append (ih₀ h₀ hnr.1 hs₀) (ih₁ h₁ hnr.2 hs₁)
  | left _ _ ih =>
    cases heq with | sum h₀ _ =>
    simp only [LLBCSharp.Ty.noRawPtrRegions, Bool.and_eq_true] at hnr; exact ih h₀ hnr.1 hsm
  | right _ _ ih =>
    cases heq with | sum _ h₁ =>
    simp only [LLBCSharp.Ty.noRawPtrRegions, Bool.and_eq_true] at hnr; exact ih h₁ hnr.2 hsm

theorem ProjResMut_of_giveBackDataTy?_none {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {γt : LLBC.ThreadId} {R : List LLBCSharp.RegionVar}
    {τ : LLBCSharp.Ty} {v_llbc : LLBC.Val} {gb : DataVal}
    (h : LLBCSharp.giveBackDataTy? R τ = none) :
    ProjResMut (GF := GF) γt R τ v_llbc gb = iprop(⌜gb = .lit .unit⌝) := by
  cases τ with
  | bool | int | unit | rawPtr _ | unsafeCell _ | ref _ _ => rfl
  | refMut ρ _ =>
    simp only [LLBCSharp.giveBackDataTy?] at h
    cases hR : R.contains ρ
    · dsimp only [ProjResMut]; simp only [hR, Bool.false_eq_true, ↓reduceIte] at h ⊢; rw [h]
    · simp only [hR, ↓reduceIte] at h; cases h
  | pair a b =>
    simp only [LLBCSharp.giveBackDataTy?, combinePairBackTy_eq_none] at h
    dsimp only [ProjResMut]; rw [h.1, h.2]
  | sum _ _ => dsimp only [ProjResMut]; rw [h]
  | adt s =>
    cases s with | mk name args szm1 m f rs bms =>
    simp only [LLBCSharp.giveBackDataTy?, LLBCSharp.combineAdtBackTys,
      combinePairBackTy_eq_none] at h
    have hempty := (adtMutBackIdxs_eq_empty_iff R ⟨name, args, szm1, m, f, rs, bms⟩).mpr h.1
    dsimp only [ProjResMut, LLBC.AdtSpec.typeArgs]; simp [hempty, h.2]

private theorem ProjResMut_equiv_of_isProjMaskSplit_none_right {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {γt : LLBC.ThreadId}
    {Rs R₁ R₂ : List LLBCSharp.RegionVar} {τ τ₁ τ₂ : LLBCSharp.Ty}
    {v_llbc : LLBC.Val} {gb : DataVal}
    (hsplit : LLBCSharp.isProjMaskSplit τ Rs τ₁ R₁ τ₂ R₂ = Bool.true)
    (hn₂ : LLBCSharp.giveBackDataTy? R₂ τ₂ = none)
    (hnr : τ.noRawPtrRegions = Bool.true) :
    ProjResMut (GF := GF) γt Rs τ v_llbc gb ⊣⊢ ProjResMut γt R₁ τ₁ v_llbc gb := by
  revert hnr
  induction τ generalizing τ₁ τ₂ v_llbc gb with
  | bool | int | unit | rawPtr _ | unsafeCell _ | ref _ _ =>
    intro _; obtain ⟨h₁, _⟩ := LLBCSharp.isProjMaskSplit_eqUpToRegions hsplit; cases h₁; exact .rfl
  | refMut ρ τ_in ih =>
    intro hnr
    obtain ⟨ρ₁, a₁, ρ₂, a₂, rfl, rfl, hρ, _, hsub⟩ := LLBCSharp.isProjMaskSplit_refMut hsplit
    simp only [LLBCSharp.Ty.noRawPtrRegions] at hnr
    obtain ⟨ha₁, _⟩ := LLBCSharp.isProjMaskSplit_eqUpToRegions hsub
    have hnr₁ := sharp_noRawPtr_of_eq hnr ha₁
    simp only [LLBCSharp.giveBackDataTy?] at hn₂
    have hR2 : R₂.contains ρ₂ = Bool.false := by cases h : R₂.contains ρ₂ <;> simp_all
    simp only [hR2, Bool.false_eq_true, ↓reduceIte] at hn₂
    have hRs : Rs.contains ρ = R₁.contains ρ₁ := by rw [hρ, hR2, Bool.or_false]
    dsimp only [ProjResMut]; rw [hRs]
    cases hR1 : R₁.contains ρ₁
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hgb := giveBackDataTy?_none_of_isProjMaskSplit hsub
      cases hg₀ : LLBCSharp.giveBackDataTy? Rs τ_in <;>
        cases hg₁ : LLBCSharp.giveBackDataTy? R₁ a₁ <;> simp_all
      cases v_llbc with
      | borrowMut _ _ => exact ih hsub hn₂
      | _ => exact .rfl
    · simp only [↓reduceIte, sharp_hasBorrows_eq_of_eqUpToRegions' ha₁]
      cases v_llbc with
      | borrowMut _ _ =>
        cases hhb : a₁.hasBorrows
        · simp only [Bool.false_eq_true, ↓reduceIte]
          have heq := sharp_eq_of_hb_false ((sharp_hasBorrows_eq_of_eqUpToRegions' ha₁).trans hhb) hnr ha₁
          subst heq; exact .rfl
        · simp only [↓reduceIte]
          constructor <;> iintro ⟨%v_in, %shr_in, Hpt, Hbag, %hm, %htok⟩ <;>
            (iexists v_in, shr_in; iframe Hpt Hbag; ipureintro)
          · exact ⟨symTyMatchesOwn_of_eqUpToRegions ha₁ hnr hm,
              symShrTokMatch_symShrLeaves_of_eq_own ha₁ hnr hm htok⟩
          · exact ⟨symTyMatchesOwn_of_eqUpToRegions ha₁.symm hnr₁ hm,
              symShrTokMatch_symShrLeaves_of_eq_own ha₁.symm hnr₁ hm htok⟩
      | _ => exact .rfl
  | pair a b iha ihb =>
    intro hnr
    obtain ⟨a₁, b₁, a₂, b₂, rfl, rfl, ha, hb⟩ := LLBCSharp.isProjMaskSplit_pair hsplit
    simp only [LLBCSharp.Ty.noRawPtrRegions, Bool.and_eq_true] at hnr
    simp only [LLBCSharp.giveBackDataTy?, combinePairBackTy_eq_none] at hn₂
    have hga := giveBackDataTy?_none_of_isProjMaskSplit ha
    have hgb := giveBackDataTy?_none_of_isProjMaskSplit hb
    dsimp only [ProjResMut]
    cases ha0 : LLBCSharp.giveBackDataTy? Rs a <;> cases hb0 : LLBCSharp.giveBackDataTy? Rs b <;>
      cases ha1 : LLBCSharp.giveBackDataTy? R₁ a₁ <;> cases hb1 : LLBCSharp.giveBackDataTy? R₁ b₁ <;>
      simp_all
    · cases v_llbc with | pair _ _ => exact ihb hb hn₂.2 | _ => exact .rfl
    · cases v_llbc with | pair _ _ => exact iha ha hn₂.1 | _ => exact .rfl
    · cases v_llbc <;> cases gb <;> try exact .rfl
      exact BI.sep_congr (iha ha hn₂.1) (ihb hb hn₂.2)
  | sum a b iha ihb =>
    intro hnr
    obtain ⟨a₁, b₁, a₂, b₂, rfl, rfl, ha, hb⟩ := LLBCSharp.isProjMaskSplit_sum hsplit
    simp only [LLBCSharp.Ty.noRawPtrRegions, Bool.and_eq_true] at hnr
    have hn₂_orig : LLBCSharp.giveBackDataTy? R₂ (.sum a₂ b₂) = none := hn₂
    simp only [LLBCSharp.giveBackDataTy?] at hn₂
    have hn₂ab : LLBCSharp.giveBackDataTy? R₂ a₂ = none ∧ LLBCSharp.giveBackDataTy? R₂ b₂ = none := by
      cases h2a : LLBCSharp.giveBackDataTy? R₂ a₂ <;> cases h2b : LLBCSharp.giveBackDataTy? R₂ b₂ <;> simp_all
    have hgs := giveBackDataTy?_none_of_isProjMaskSplit hsplit
    dsimp only [ProjResMut]
    cases hs0 : LLBCSharp.giveBackDataTy? Rs (.sum a b) <;>
      cases hs1 : LLBCSharp.giveBackDataTy? R₁ (.sum a₁ b₁) <;> simp_all
    · cases v_llbc <;> cases gb <;> try exact .rfl
      · exact iha ha hn₂ab.1
      · exact ihb hb hn₂ab.2
  | adt s =>
    intro _
    obtain ⟨h₁, h₂⟩ := LLBCSharp.isProjMaskSplit_eqUpToRegions hsplit
    cases h₁ with | adt hs₁ => cases h₂ with | adt hs₂ =>
    rename_i s₁ s₂
    obtain ⟨_, _, _, hm_args⟩ := isProjMaskSplit_adt_decomp hsplit
    obtain ⟨_, _, _, _, hsub₁, _, _, hperm⟩ := adtMutBackIdxs_split_disj_and_merged hsplit
    simp only [LLBCSharp.giveBackDataTy?] at hn₂
    have hnil₂ : adtMutBackIdxs R₂ s₂ = [] := by
      cases s₂; dsimp only [LLBCSharp.combineAdtBackTys] at hn₂; rw [combinePairBackTy_eq_none] at hn₂
      exact List.isEmpty_iff.mp ((adtMutBackIdxs_eq_empty_iff R₂ _).mpr hn₂.1)
    have hargs₂_none : LLBCSharp.giveBackDataTyList? R₂ s₂.typeArgs = none := by
      cases s₂; dsimp only [LLBCSharp.combineAdtBackTys] at hn₂; rw [combinePairBackTy_eq_none] at hn₂
      exact hn₂.2
    have hperm₁ : (adtMutBackIdxs R₁ s₁).Perm (adtMutBackIdxs Rs s) := by simpa [hnil₂] using hperm
    have hidxs_eq : adtMutBackIdxs R₁ s₁ = adtMutBackIdxs Rs s :=
      hsub₁.eq_of_length_le (Nat.le_of_eq hperm₁.length_eq.symm)
    have harg_s1 : LLBC.TyList.EqUpToRegions s.typeArgs s₁.typeArgs := by cases hs₁; assumption
    have harg_s2 : LLBC.TyList.EqUpToRegions s.typeArgs s₂.typeArgs := by cases hs₂; assumption
    have hargs_iff : LLBCSharp.giveBackDataTyList? Rs s.typeArgs = none ↔
        LLBCSharp.giveBackDataTyList? R₁ s₁.typeArgs = none := by
      have ha := giveBackDataTyList?_none_of_maskSplit harg_s1 harg_s2 hm_args; simp_all
    have hargs_none_eq : (LLBCSharp.giveBackDataTyList? Rs s.typeArgs).isNone =
        (LLBCSharp.giveBackDataTyList? R₁ s₁.typeArgs).isNone := by
      cases ha0 : LLBCSharp.giveBackDataTyList? Rs s.typeArgs <;>
        cases ha1 : LLBCSharp.giveBackDataTyList? R₁ s₁.typeArgs <;> simp_all
    dsimp only [ProjResMut]; rw [hidxs_eq, hargs_none_eq]
    split
    · exact .rfl
    · split
      · have hadt : ∀ {s_llbc} (entry : LLBC.Iris.SemAdtEntry hlc GF s_llbc) key,
            iprop(⌜LLBC.AdtSpec.EqUpToRegions s_llbc s⌝ ∗ adtMutProjList γt Rs s entry key gb) ⊣⊢
            iprop(⌜LLBC.AdtSpec.EqUpToRegions s_llbc s₁⌝ ∗ adtMutProjList γt R₁ s₁ entry key gb) := by
          intro s_llbc entry key; dsimp only [adtMutProjList]; rw [hidxs_eq]
          constructor <;> iintro ⟨%heq, H⟩ <;> isplit
          · ipureintro; exact heq.trans hs₁
          · iexact H
          · ipureintro; exact heq.trans hs₁.symm
          · iexact H
        cases v_llbc with
        | adt => exact hadt _ _
        | adtShr => exact hadt _ _
        | _ => exact .rfl
      · exact .rfl

private theorem ProjResMut_equiv_of_isProjMaskSplit_none_left {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {γt : LLBC.ThreadId}
    {Rs R₁ R₂ : List LLBCSharp.RegionVar} {τ τ₁ τ₂ : LLBCSharp.Ty}
    {v_llbc : LLBC.Val} {gb : DataVal}
    (hsplit : LLBCSharp.isProjMaskSplit τ Rs τ₁ R₁ τ₂ R₂ = Bool.true)
    (hn₁ : LLBCSharp.giveBackDataTy? R₁ τ₁ = none)
    (hnr : τ.noRawPtrRegions = Bool.true) :
    ProjResMut (GF := GF) γt Rs τ v_llbc gb ⊣⊢ ProjResMut γt R₂ τ₂ v_llbc gb :=
  ProjResMut_equiv_of_isProjMaskSplit_none_right (isProjMaskSplit_symm hsplit) hn₁ hnr

private theorem sublist_filter_contains_self :
    ∀ {l₁ l : List Nat}, l₁.Sublist l → l.Nodup → l.filter (fun x => l₁.contains x) = l₁
  | [], [], .slnil, _ => rfl
  | l₁, a :: tl, .cons _ htl, hnd => by
    have hnd_tl := (List.nodup_cons.mp hnd).2
    have hcf : l₁.contains a = Bool.false :=
      Bool.eq_false_iff.mpr fun hc => (List.nodup_cons.mp hnd).1 (htl.mem (List.contains_iff_mem.mp hc))
    simp only [List.filter_cons, hcf, Bool.false_eq_true, ↓reduceIte]; exact sublist_filter_contains_self htl hnd_tl
  | a :: l₁', _ :: tl, .cons_cons _ htl, hnd => by
    have ⟨hna, hnd_tl⟩ := List.nodup_cons.mp hnd
    simp only [List.filter_cons, List.contains_cons, beq_self_eq_true, Bool.true_or, ↓reduceIte,
      List.cons.injEq, _root_.true_and]
    have hcongr : ∀ y ∈ tl, (y == a || l₁'.contains y) = l₁'.contains y := fun y hy => by
      have hne : (y == a) = Bool.false := beq_false_of_ne fun he => hna (he ▸ hy)
      simp [hne]
    rw [List.filter_congr hcongr]; exact sublist_filter_contains_self htl hnd_tl

private theorem list_zip_fst_snd {α β : Type _} :
    ∀ (l : List (α × β)), (l.map Prod.fst).zip (l.map Prod.snd) = l
  | [] => rfl | (_, _) :: tl => by simp [list_zip_fst_snd tl]

private theorem list_map_fst_filter {α β : Type _} (P : α → Bool) :
    ∀ (l : List (α × β)), (l.filter (fun p => P p.1)).map Prod.fst = (l.map Prod.fst).filter P
  | [] => rfl | (a, _) :: tl => by cases h : P a <;> simp [h, list_map_fst_filter P tl]

private theorem list_nodup_of_map_fst {α β : Type _} :
    ∀ {l : List (α × β)}, (l.map Prod.fst).Nodup → l.Nodup
  | [], _ => .nil
  | (_, _) :: tl, h => by
    simp only [List.map_cons, List.nodup_cons] at h
    exact List.nodup_cons.mpr ⟨fun hm => h.1 (List.mem_map_of_mem hm), list_nodup_of_map_fst h.2⟩

private theorem list_nodup_getElem_inj {α : Type _} :
    ∀ {l : List α}, l.Nodup → ∀ {i j : Nat} (hi : i < l.length) (hj : j < l.length), l[i] = l[j] → i = j
  | _ :: _, _, 0, 0, _, _, _ => rfl
  | _ :: _, hnd, 0, j + 1, _, hj, he => by
    simp only [List.getElem_cons_zero, List.getElem_cons_succ] at he
    exact absurd (he ▸ List.getElem_mem (Nat.lt_of_succ_lt_succ hj)) (List.nodup_cons.mp hnd).1
  | _ :: _, hnd, i + 1, 0, hi, _, he => by
    simp only [List.getElem_cons_zero, List.getElem_cons_succ] at he
    exact absurd (he.symm ▸ List.getElem_mem (Nat.lt_of_succ_lt_succ hi)) (List.nodup_cons.mp hnd).1
  | _ :: _, hnd, i + 1, j + 1, _, _, he => congrArg Nat.succ (list_nodup_getElem_inj (List.nodup_cons.mp hnd).2 _ _ he)

private theorem split_adt_perm {idxs₁ idxs₂ mergedIdxs : List Nat}
    (hdisj : List.Disjoint idxs₁ idxs₂) (hnd_m : mergedIdxs.Nodup)
    (hsub₁ : idxs₁.Sublist mergedIdxs) (hsub₂ : idxs₂.Sublist mergedIdxs) (hperm : (idxs₁ ++ idxs₂).Perm mergedIdxs)
    {pairs : List (Nat × DataVal)} (hfst : pairs.map Prod.fst = mergedIdxs) :
    let p₁ := pairs.filter (fun p => idxs₁.contains p.1); let p₂ := pairs.filter (fun p => idxs₂.contains p.1)
    idxs₁.zip (p₁.map Prod.snd) = p₁ ∧ idxs₂.zip (p₂.map Prod.snd) = p₂ ∧
    (p₁.map Prod.snd).length = idxs₁.length ∧ (p₂.map Prod.snd).length = idxs₂.length ∧ (p₁ ++ p₂).Perm pairs := by
  intro p₁ p₂
  have hfst₁ : p₁.map Prod.fst = idxs₁ := by dsimp only [p₁]; rw [list_map_fst_filter, hfst]; exact sublist_filter_contains_self hsub₁ hnd_m
  have hfst₂ : p₂.map Prod.fst = idxs₂ := by dsimp only [p₂]; rw [list_map_fst_filter, hfst]; exact sublist_filter_contains_self hsub₂ hnd_m
  have hnd_pairs : pairs.Nodup := list_nodup_of_map_fst (hfst ▸ hnd_m)
  have hnd₁₂ : (p₁ ++ p₂).Nodup := List.nodup_append.mpr ⟨hnd_pairs.filter _, hnd_pairs.filter _, fun x hx y hy he => by
    subst he; simp only [p₁, p₂, List.mem_filter, List.contains_iff_mem] at hx hy; exact hdisj hx.2 hy.2⟩
  refine ⟨by rw [← hfst₁, list_zip_fst_snd], by rw [← hfst₂, list_zip_fst_snd],
    by simpa using congrArg List.length hfst₁, by simpa using congrArg List.length hfst₂,
    (List.perm_ext_iff_of_nodup hnd₁₂ hnd_pairs).mpr fun x => ?_⟩
  simp only [p₁, p₂, List.mem_append, List.mem_filter, List.contains_iff_mem]; constructor
  · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
  · intro hx
    rcases List.mem_append.mp (hperm.symm.subset (hfst ▸ List.mem_map_of_mem hx)) with h1 | h2
    · exact Or.inl ⟨hx, h1⟩
    · exact Or.inr ⟨hx, h2⟩

private theorem list_mapM_some_of_forall {α β : Type _} (f : α → Option β) :
    ∀ (l : List α), (∀ x ∈ l, ∃ y, f x = some y) →
      ∃ ys, l.mapM f = some ys ∧ ys.length = l.length ∧ ∀ x y, (x, y) ∈ l.zip ys → f x = some y
  | [], _ => ⟨[], rfl, rfl, fun _ _ h => by cases h⟩
  | a :: tl, h => by
    obtain ⟨y, hy⟩ := h a List.mem_cons_self
    obtain ⟨ys, hmap, hlen, hmem⟩ := list_mapM_some_of_forall f tl fun z hz => h z (List.mem_cons_of_mem _ hz)
    refine ⟨y :: ys, by simp [hy, hmap], by simp [hlen], fun x v hv => ?_⟩
    rcases List.mem_cons.mp hv with he | htl
    · cases he; exact hy
    · exact hmem x v htl

private theorem list_map_fst_zip_eq {α β : Type _} :
    ∀ (l₁ : List α) (l₂ : List β), l₁.length = l₂.length → (l₁.zip l₂).map Prod.fst = l₁
  | [], [], _ => rfl | _ :: t₁, _ :: t₂, h => by simp [list_map_fst_zip_eq t₁ t₂ (by simp_all)]

private theorem merge_adt_mapM_perm {idxs₁ idxs₂ mergedIdxs : List Nat}
    (hnd_m : mergedIdxs.Nodup) (hperm : (idxs₁ ++ idxs₂).Perm mergedIdxs)
    {p₁ p₂ : List (Nat × DataVal)} (hfst₁ : p₁.map Prod.fst = idxs₁) (hfst₂ : p₂.map Prod.fst = idxs₂) :
    let allPairs := p₁ ++ p₂
    ∃ vals, mergedIdxs.mapM (fun idx => (allPairs.find? (·.1 == idx)).map Prod.snd) = some vals ∧
      vals.length = mergedIdxs.length ∧ (mergedIdxs.zip vals).Perm allPairs := by
  intro allPairs
  have hfst_all : allPairs.map Prod.fst = idxs₁ ++ idxs₂ := by simp [allPairs, hfst₁, hfst₂]
  have hnd_fst : (allPairs.map Prod.fst).Nodup := hfst_all ▸ hperm.nodup_iff.mpr hnd_m
  have hnd_all : allPairs.Nodup := list_nodup_of_map_fst hnd_fst
  have hex : ∀ idx ∈ mergedIdxs, ∃ v, (allPairs.find? (·.1 == idx)).map Prod.snd = some v := by
    intro idx hidx
    rcases List.mem_map.mp (hfst_all ▸ hperm.symm.subset hidx) with ⟨⟨k, v⟩, hmem, hk⟩
    dsimp only at hk; subst hk
    have hne : (allPairs.find? (·.1 == k)).isSome = Bool.true := List.find?_isSome.mpr ⟨(k, v), hmem, beq_self_eq_true k⟩
    cases hf : allPairs.find? (·.1 == k) with | none => rw [hf] at hne; cases hne | some q => exact ⟨q.2, by simp⟩
  obtain ⟨vals, hmap, hlen, hzip_f⟩ := list_mapM_some_of_forall _ mergedIdxs hex
  have hnd_zip : (mergedIdxs.zip vals).Nodup :=
    list_nodup_of_map_fst ((list_map_fst_zip_eq mergedIdxs vals hlen.symm).symm ▸ hnd_m)
  refine ⟨vals, hmap, hlen, (List.perm_ext_iff_of_nodup hnd_zip hnd_all).mpr fun ⟨k, v⟩ => ⟨fun hkv => ?_, fun hkv => ?_⟩⟩
  · have hf := hzip_f k v hkv; simp only [Option.map_eq_some_iff] at hf
    rcases hf with ⟨⟨k', v'⟩, hfind, rfl⟩
    have hpred := List.find?_some hfind; simp only [beq_iff_eq] at hpred; subst hpred; exact List.mem_of_find?_eq_some hfind
  · rcases List.mem_iff_getElem.mp (hperm.subset (hfst_all ▸ List.mem_map_of_mem hkv)) with ⟨i, hi, rfl⟩
    have hiz : i < (mergedIdxs.zip vals).length := by rw [List.length_zip, hlen, Nat.min_self]; exact hi
    have hmem_z : (mergedIdxs[i], vals[i]) ∈ mergedIdxs.zip vals := by simpa [List.getElem_zip] using List.getElem_mem hiz
    have hf := hzip_f _ _ hmem_z; simp only [Option.map_eq_some_iff] at hf
    rcases hf with ⟨⟨k', v'⟩, hfind, hv'⟩; dsimp only at hv'
    have hpred := List.find?_some hfind; simp only [beq_iff_eq] at hpred
    rcases List.mem_iff_getElem.mp (List.mem_of_find?_eq_some hfind) with ⟨j₁, hj₁, hj₁_eq⟩
    rcases List.mem_iff_getElem.mp hkv with ⟨j₂, hj₂, hj₂_eq⟩
    have hj_eq := list_nodup_getElem_inj hnd_fst (by simpa using hj₁) (by simpa using hj₂) (by simp [hj₁_eq, hj₂_eq, hpred])
    subst hj_eq; have heq_v : v' = v := (Prod.mk.inj (hj₁_eq.symm.trans hj₂_eq)).2; subst hv'; subst heq_v; exact hmem_z

private theorem projResMut_pair_of_combinePairGB {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {γt : LLBC.ThreadId} {R : List LLBCSharp.RegionVar}
    {a b : LLBCSharp.Ty} {v₀ v₁ : LLBC.Val} {x y d : DataVal}
    (hs : (LLBCSharp.giveBackDataTy? R (.pair a b)).isSome = Bool.true)
    (hcomb : LLBCSharp.combinePairGB (if (LLBCSharp.giveBackDataTy? R a).isSome then some x else none)
      (if (LLBCSharp.giveBackDataTy? R b).isSome then some y else none) = some d) :
    ProjResMut (GF := GF) γt R a v₀ x ∗ ProjResMut γt R b v₁ y ⊢ ProjResMut γt R (.pair a b) (.pair v₀ v₁) d := by
  dsimp only [ProjResMut]
  cases ha : LLBCSharp.giveBackDataTy? R a <;> cases hb : LLBCSharp.giveBackDataTy? R b
  · simp [LLBCSharp.giveBackDataTy?, ha, hb, LLBCSharp.combinePairBackTy] at hs
  · simp [ha, hb, LLBCSharp.combinePairGB] at hcomb; subst hcomb; iintro ⟨_, Hy⟩; iexact Hy
  · simp [ha, hb, LLBCSharp.combinePairGB] at hcomb; subst hcomb; iintro ⟨Hx, _⟩; iexact Hx
  · simp [ha, hb, LLBCSharp.combinePairGB] at hcomb; subst hcomb; exact .rfl

private theorem projResMut_pair_to_splitRegGBsPair {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {γt : LLBC.ThreadId} {R : List LLBCSharp.RegionVar}
    {a b : LLBCSharp.Ty} {v_llbc : LLBC.Val} {d : DataVal}
    (hs : (LLBCSharp.giveBackDataTy? R (.pair a b)).isSome = Bool.true) :
    let (l, r) := LLBCSharp.splitRegGBsPair R a b d
    ProjResMut (GF := GF) γt R (.pair a b) v_llbc d ⊢
      ∃ v₀ v₁, ⌜v_llbc = .pair v₀ v₁⌝ ∗
        ⌜!(l.isNone && r.isNone) ∧ (l.isSome ↔ (LLBCSharp.giveBackDataTy? R a).isSome) ∧
          (r.isSome ↔ (LLBCSharp.giveBackDataTy? R b).isSome)⌝ ∗
        ProjResMut γt R a v₀ (l.getD (.lit .unit)) ∗ ProjResMut γt R b v₁ (r.getD (.lit .unit)) := by
  dsimp only [ProjResMut, LLBCSharp.splitRegGBsPair]
  cases ha : LLBCSharp.giveBackDataTy? R a <;> cases hb : LLBCSharp.giveBackDataTy? R b <;> simp only [Option.getD]
  · simp [LLBCSharp.giveBackDataTy?, ha, hb, LLBCSharp.combinePairBackTy] at hs
  · cases v_llbc <;> try (dsimp only; iintro Hf; iexfalso; iexact Hf)
    rename_i v₀ v₁; dsimp only; iintro H; iexists v₀, v₁; isplit; · ipureintro; rfl
    isplit; · ipureintro; simp
    isplitl []; · rw [ProjResMut_of_giveBackDataTy?_none ha]; ipureintro; rfl
    iexact H
  · cases v_llbc <;> try (dsimp only; iintro Hf; iexfalso; iexact Hf)
    rename_i v₀ v₁; dsimp only; iintro H; iexists v₀, v₁; isplit; · ipureintro; rfl
    isplit; · ipureintro; simp
    isplitl [H]; · iexact H
    rw [ProjResMut_of_giveBackDataTy?_none hb]; ipureintro; rfl
  · cases v_llbc <;> try (dsimp only; iintro Hf; iexfalso; iexact Hf)
    rename_i v₀ v₁; cases d <;> try (dsimp only; iintro Hf; iexfalso; iexact Hf)
    rename_i d₀ d₁; dsimp only; iintro ⟨H₀, H₁⟩; iexists v₀, v₁; isplit; · ipureintro; rfl
    isplit; · ipureintro; simp
    isplitl [H₀]; · iexact H₀
    iexact H₁

private theorem projResMut_pair_fields_split {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {γt : LLBC.ThreadId}
    {Rs R₁ R₂ : List LLBCSharp.RegionVar} {a b a₁ b₁ a₂ b₂ : LLBCSharp.Ty}
    {v_llbc : LLBC.Val} {gb : DataVal}
    (ha : LLBCSharp.isProjMaskSplit a Rs a₁ R₁ a₂ R₂ = Bool.true)
    (hb : LLBCSharp.isProjMaskSplit b Rs b₁ R₁ b₂ R₂ = Bool.true)
    (hs : (LLBCSharp.giveBackDataTy? Rs (.pair a b)).isSome = Bool.true) :
    let hasL := (LLBCSharp.giveBackDataTy? R₁ a₁).isSome || (LLBCSharp.giveBackDataTy? R₂ a₂).isSome
    let hasR := (LLBCSharp.giveBackDataTy? R₁ b₁).isSome || (LLBCSharp.giveBackDataTy? R₂ b₂).isSome
    ProjResMut (GF := GF) γt Rs (.pair a b) v_llbc gb ⊢
      ∃ v₀ v₁ dl dr, ⌜v_llbc = .pair v₀ v₁ ∧
        (if hasL && hasR then gb = .pair dl dr
         else if hasL && !hasR then dl = gb ∧ dr = .lit .unit
         else (!hasL && hasR) = Bool.true ∧ dl = .lit .unit ∧ dr = gb)⌝ ∗
        ProjResMut γt Rs a v₀ dl ∗ ProjResMut γt Rs b v₁ dr := by
  have hL : ((LLBCSharp.giveBackDataTy? R₁ a₁).isSome || (LLBCSharp.giveBackDataTy? R₂ a₂).isSome) =
      (LLBCSharp.giveBackDataTy? Rs a).isSome := (giveBackDataTy?_isSome_of_isProjMaskSplit ha).symm
  have hR : ((LLBCSharp.giveBackDataTy? R₁ b₁).isSome || (LLBCSharp.giveBackDataTy? R₂ b₂).isSome) =
      (LLBCSharp.giveBackDataTy? Rs b).isSome := (giveBackDataTy?_isSome_of_isProjMaskSplit hb).symm
  dsimp only [ProjResMut]
  cases ha0 : LLBCSharp.giveBackDataTy? Rs a <;> cases hb0 : LLBCSharp.giveBackDataTy? Rs b
  · simp [LLBCSharp.giveBackDataTy?, ha0, hb0, LLBCSharp.combinePairBackTy] at hs
  · cases v_llbc <;> try (iintro Hf; iexfalso; iexact Hf)
    rename_i v₀ v₁; iintro H; iexists v₀, v₁, (.lit .unit), gb
    isplit; · ipureintro; simp [hL, hR, ha0, hb0]
    isplitl []; · rw [ProjResMut_of_giveBackDataTy?_none ha0]; ipureintro; rfl
    iexact H
  · cases v_llbc <;> try (iintro Hf; iexfalso; iexact Hf)
    rename_i v₀ v₁; iintro H; iexists v₀, v₁, gb, (.lit .unit)
    isplit; · ipureintro; simp [hL, hR, ha0, hb0]
    isplitl [H]; · iexact H
    rw [ProjResMut_of_giveBackDataTy?_none hb0]; ipureintro; rfl
  · cases v_llbc <;> try (iintro Hf; iexfalso; iexact Hf)
    rename_i v₀ v₁; cases gb <;> try (iintro Hf; iexfalso; iexact Hf)
    rename_i dl dr; iintro ⟨Hl, Hr⟩; iexists v₀, v₁, dl, dr
    isplit; · ipureintro; simp [hL, hR, ha0, hb0]
    isplitl [Hl]; · iexact Hl
    iexact Hr

private theorem projResMut_split_none_left {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {γt : LLBC.ThreadId} {Rs R₁ R₂ : List LLBCSharp.RegionVar}
    {τ τ₁ τ₂ : LLBCSharp.Ty} {v_llbc : LLBC.Val} {gb : DataVal}
    (hsplit : LLBCSharp.isProjMaskSplit τ Rs τ₁ R₁ τ₂ R₂ = Bool.true)
    (hn₁ : LLBCSharp.giveBackDataTy? R₁ τ₁ = none) (hnr : τ.noRawPtrRegions = Bool.true) :
    ProjResMut (GF := GF) γt Rs τ v_llbc gb ⊢
      ∃ gb₁ gb₂, ⌜LLBCSharp.splitGB R₁ R₂ τ₁ τ₂ τ gb = some (gb₁, gb₂)⌝ ∗
        ProjResMut γt R₁ τ₁ v_llbc gb₁ ∗ ProjResMut γt R₂ τ₂ v_llbc gb₂ := by
  cases h2 : LLBCSharp.giveBackDataTy? R₂ τ₂
  · rw [ProjResMut_of_giveBackDataTy?_none ((giveBackDataTy?_none_of_isProjMaskSplit hsplit).mpr ⟨hn₁, h2⟩)]
    iintro _; iexists (.lit .unit), (.lit .unit)
    isplit; · ipureintro; unfold LLBCSharp.splitGB; simp [hn₁, h2]
    rw [ProjResMut_of_giveBackDataTy?_none hn₁, ProjResMut_of_giveBackDataTy?_none h2]; isplitl [] <;> (ipureintro; rfl)
  · have heqv := ProjResMut_equiv_of_isProjMaskSplit_none_left (GF := GF) (γt := γt) (v_llbc := v_llbc) (gb := gb) hsplit hn₁ hnr
    iintro H; iexists (.lit .unit), gb; isplit; · ipureintro; unfold LLBCSharp.splitGB; simp [hn₁, h2]
    rw [ProjResMut_of_giveBackDataTy?_none hn₁]; isplitl []; · ipureintro; rfl
    iapply heqv.mp; iexact H

private theorem projResMut_split_none_right {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {γt : LLBC.ThreadId} {Rs R₁ R₂ : List LLBCSharp.RegionVar}
    {τ τ₁ τ₂ : LLBCSharp.Ty} {v_llbc : LLBC.Val} {gb : DataVal}
    (hsplit : LLBCSharp.isProjMaskSplit τ Rs τ₁ R₁ τ₂ R₂ = Bool.true)
    (hn₂ : LLBCSharp.giveBackDataTy? R₂ τ₂ = none) (hnr : τ.noRawPtrRegions = Bool.true) :
    ProjResMut (GF := GF) γt Rs τ v_llbc gb ⊢
      ∃ gb₁ gb₂, ⌜LLBCSharp.splitGB R₁ R₂ τ₁ τ₂ τ gb = some (gb₁, gb₂)⌝ ∗
        ProjResMut γt R₁ τ₁ v_llbc gb₁ ∗ ProjResMut γt R₂ τ₂ v_llbc gb₂ := by
  have heqv := ProjResMut_equiv_of_isProjMaskSplit_none_right (GF := GF) (γt := γt) (v_llbc := v_llbc) (gb := gb) hsplit hn₂ hnr
  cases h1 : LLBCSharp.giveBackDataTy? R₁ τ₁
  · rw [ProjResMut_of_giveBackDataTy?_none ((giveBackDataTy?_none_of_isProjMaskSplit hsplit).mpr ⟨h1, hn₂⟩)]
    iintro _; iexists (.lit .unit), (.lit .unit)
    isplit; · ipureintro; unfold LLBCSharp.splitGB; simp [h1, hn₂]
    rw [ProjResMut_of_giveBackDataTy?_none h1, ProjResMut_of_giveBackDataTy?_none hn₂]; isplitl [] <;> (ipureintro; rfl)
  · iintro H; iexists gb, (.lit .unit); isplit; · ipureintro; unfold LLBCSharp.splitGB; simp [h1, hn₂]
    rw [ProjResMut_of_giveBackDataTy?_none hn₂]; isplitl [H]; · iapply heqv.mp; iexact H
    ipureintro; rfl

private theorem buildAdtGB_eq_some_of_ne_nil :
    ∀ {l : List DataVal}, l ≠ [] → ∃ d, LLBCSharp.buildAdtGB l = some d
  | [x], _ => ⟨x, rfl⟩ | _ :: _ :: _, _ => ⟨_, rfl⟩

private theorem adtMutBackIdxs_ne_nil_of_giveBack {R : List LLBCSharp.RegionVar} {s : LLBC.AdtSpec}
    {dt : LLBCSharp.DataTy} (h1 : LLBCSharp.giveBackDataTy? R (.adt s) = some dt)
    (hargs : LLBCSharp.giveBackDataTyList? R s.typeArgs = none) : adtMutBackIdxs R s ≠ [] := by
  intro hnil; cases s with | mk name args szm model flags rs bms =>
  have hreg := (adtMutBackIdxs_eq_empty_iff R ⟨name, args, szm, model, flags, rs, bms⟩).mp (List.isEmpty_iff.mpr hnil)
  dsimp only [LLBCSharp.giveBackDataTy?, LLBCSharp.combineAdtBackTys] at h1
  dsimp only [LLBC.AdtSpec.typeArgs] at hargs
  have hfold : List.foldl (fun acc (x : LLBC.RegionVar × Option LLBC.ModelTy) => match x.snd with
    | some m => if R.contains x.fst then LLBCSharp.combinePairBackTy acc (some (LLBCSharp.modelTyToBackDataTy name m)) else acc
    | none => acc) none (rs.zip bms) = none := hreg
  erw [hfold, hargs] at h1; cases h1

private theorem adt_both_some_idx_props {s s₁ s₂ : LLBC.AdtSpec} {Rs R₁ R₂ : List LLBCSharp.RegionVar}
    {dt₁ dt₂ : LLBCSharp.DataTy}
    (hsplit : LLBCSharp.isProjMaskSplit (.adt s) Rs (.adt s₁) R₁ (.adt s₂) R₂ = Bool.true)
    (h1 : LLBCSharp.giveBackDataTy? R₁ (.adt s₁) = some dt₁)
    (h2 : LLBCSharp.giveBackDataTy? R₂ (.adt s₂) = some dt₂)
    (ha1 : LLBCSharp.giveBackDataTyList? R₁ s₁.typeArgs = none)
    (ha2 : LLBCSharp.giveBackDataTyList? R₂ s₂.typeArgs = none) :
    List.Disjoint (adtMutBackIdxs R₁ s₁) (adtMutBackIdxs R₂ s₂) ∧ (adtMutBackIdxs Rs s).Nodup ∧
    (adtMutBackIdxs R₁ s₁).Sublist (adtMutBackIdxs Rs s) ∧ (adtMutBackIdxs R₂ s₂).Sublist (adtMutBackIdxs Rs s) ∧
    (List.range s.regionArgs.length).filter (fun idx => (adtMutBackIdxs R₁ s₁).contains idx || (adtMutBackIdxs R₂ s₂).contains idx) = adtMutBackIdxs Rs s ∧
    (adtMutBackIdxs R₁ s₁ ++ adtMutBackIdxs R₂ s₂).Perm (adtMutBackIdxs Rs s) ∧
    adtMutBackIdxs R₁ s₁ ≠ [] ∧ adtMutBackIdxs R₂ s₂ ≠ [] ∧ adtMutBackIdxs Rs s ≠ [] ∧
    (adtMutBackIdxs R₁ s₁).isEmpty = Bool.false ∧ (adtMutBackIdxs R₂ s₂).isEmpty = Bool.false ∧
    (adtMutBackIdxs Rs s).isEmpty = Bool.false := by
  obtain ⟨hdisj, _, _, hps, hsub1, hsub2, hfilt, hperm⟩ := adtMutBackIdxs_split_disj_and_merged hsplit
  have hne1 := adtMutBackIdxs_ne_nil_of_giveBack h1 ha1
  have hne2 := adtMutBackIdxs_ne_nil_of_giveBack h2 ha2
  have hnes : (adtMutBackIdxs Rs s).isEmpty = Bool.false := by
    cases hs_e : (adtMutBackIdxs Rs s).isEmpty
    · rfl
    · have hl := hperm.length_eq; rw [List.isEmpty_iff.mp hs_e, List.length_nil, List.length_append] at hl
      exact absurd (List.eq_nil_of_length_eq_zero (by omega)) hne1
  exact ⟨hdisj, hps.imp Nat.ne_of_lt, hsub1, hsub2, hfilt, hperm, hne1, hne2,
    fun h => by simp [h] at hnes,
    Bool.eq_false_iff.mpr fun h => hne1 (List.isEmpty_iff.mp h),
    Bool.eq_false_iff.mpr fun h => hne2 (List.isEmpty_iff.mp h), hnes⟩

private theorem refMut_both_some_regions {Rs R₁ R₂ : List LLBCSharp.RegionVar}
    {ρ ρ₁ ρ₂ : LLBC.RegionVar} {a a₁ a₂ : LLBCSharp.Ty} {dt₁ dt₂ : LLBCSharp.DataTy}
    (hρ : Rs.contains ρ = (R₁.contains ρ₁ || R₂.contains ρ₂))
    (hdisj : (!(R₁.contains ρ₁ && R₂.contains ρ₂)) = Bool.true)
    (hsub : LLBCSharp.isProjMaskSplit a Rs a₁ R₁ a₂ R₂ = Bool.true)
    (h1 : LLBCSharp.giveBackDataTy? R₁ (.refMut ρ₁ a₁) = some dt₁)
    (h2 : LLBCSharp.giveBackDataTy? R₂ (.refMut ρ₂ a₂) = some dt₂)
    (hn1 : (!(R₁.contains ρ₁ && (LLBCSharp.giveBackDataTy? R₂ a₂).isSome)) = Bool.true)
    (hn2 : (!(R₂.contains ρ₂ && (LLBCSharp.giveBackDataTy? R₁ a₁).isSome)) = Bool.true) :
    R₁.contains ρ₁ = Bool.false ∧ R₂.contains ρ₂ = Bool.false ∧ Rs.contains ρ = Bool.false ∧
      ∃ d₁ d₂ ds, LLBCSharp.giveBackDataTy? R₁ a₁ = some d₁ ∧
        LLBCSharp.giveBackDataTy? R₂ a₂ = some d₂ ∧ LLBCSharp.giveBackDataTy? Rs a = some ds := by
  have hR1 : R₁.contains ρ₁ = Bool.false := by
    cases hc1 : R₁.contains ρ₁; · rfl
    · have hR2 : R₂.contains ρ₂ = Bool.false := by
        cases hc2 : R₂.contains ρ₂
        · rfl
        · rw [hc1, hc2] at hdisj; cases hdisj
      simp only [LLBCSharp.giveBackDataTy?, hR2, Bool.false_eq_true, ↓reduceIte] at h2
      simp only [hc1, h2, Option.isSome_some, Bool.and_self, Bool.not_true] at hn1; cases hn1
  have hR2 : R₂.contains ρ₂ = Bool.false := by
    cases hc2 : R₂.contains ρ₂; · rfl
    · simp only [LLBCSharp.giveBackDataTy?, hR1, Bool.false_eq_true, ↓reduceIte] at h1
      simp only [hc2, h1, Option.isSome_some, Bool.and_self, Bool.not_true] at hn2; cases hn2
  simp only [LLBCSharp.giveBackDataTy?, hR1, hR2, Bool.false_eq_true, ↓reduceIte] at h1 h2
  have hga := giveBackDataTy?_isSome_of_isProjMaskSplit hsub
  cases hs : LLBCSharp.giveBackDataTy? Rs a with
  | none => simp [hs, h1] at hga
  | some ds => exact ⟨hR1, hR2, by rw [hρ, hR1, hR2], dt₁, dt₂, ds, h1, h2, rfl⟩

private theorem combinePairGB_some_exists {R : List LLBCSharp.RegionVar} {a b : LLBCSharp.Ty}
    {dt : LLBCSharp.DataTy} (h : LLBCSharp.giveBackDataTy? R (.pair a b) = some dt) (x y : DataVal) :
    ∃ d, LLBCSharp.combinePairGB (if (LLBCSharp.giveBackDataTy? R a).isSome then some x else none)
      (if (LLBCSharp.giveBackDataTy? R b).isSome then some y else none) = some d := by
  cases ha : LLBCSharp.giveBackDataTy? R a <;> cases hb : LLBCSharp.giveBackDataTy? R b
  · simp [LLBCSharp.giveBackDataTy?, ha, hb, LLBCSharp.combinePairBackTy] at h
  · exact ⟨y, by simp [LLBCSharp.combinePairGB]⟩
  · exact ⟨x, by simp [LLBCSharp.combinePairGB]⟩
  · exact ⟨.pair x y, by simp [LLBCSharp.combinePairGB]⟩

theorem ProjResMut_split {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    {γt : LLBC.ThreadId} {Rs R₁ R₂ : List LLBCSharp.RegionVar}
    {τ τ₁ τ₂ : LLBCSharp.Ty} {v_llbc : LLBC.Val} {gb : DataVal}
    (hsplit : LLBCSharp.isProjMaskSplit τ Rs τ₁ R₁ τ₂ R₂ = Bool.true)
    (hnr : τ.noRawPtrRegions = Bool.true)
    (hnoNested : noNestedRefMutSplit R₁ R₂ τ₁ τ₂ = Bool.true) :
    ProjResMut (GF := GF) γt Rs τ v_llbc gb ⊢
      ∃ gb₁ gb₂, ⌜LLBCSharp.splitGB R₁ R₂ τ₁ τ₂ τ gb = some (gb₁, gb₂)⌝ ∗
        ProjResMut γt R₁ τ₁ v_llbc gb₁ ∗ ProjResMut γt R₂ τ₂ v_llbc gb₂ := by
  revert hnr hnoNested
  induction τ generalizing τ₁ τ₂ v_llbc gb with
  | bool | int | unit | rawPtr _ | unsafeCell _ | ref _ _ =>
    intro hnr _; obtain ⟨h₁, _⟩ := LLBCSharp.isProjMaskSplit_eqUpToRegions hsplit
    exact projResMut_split_none_left hsplit (by cases h₁; rfl) hnr
  | refMut ρ a ih =>
    intro hnr hnoNested
    obtain ⟨ρ₁, a₁, ρ₂, a₂, rfl, rfl, hρ, hdisj, hsub⟩ := LLBCSharp.isProjMaskSplit_refMut hsplit
    cases h1 : LLBCSharp.giveBackDataTy? R₁ (.refMut ρ₁ a₁); · exact projResMut_split_none_left hsplit h1 hnr
    cases h2 : LLBCSharp.giveBackDataTy? R₂ (.refMut ρ₂ a₂); · exact projResMut_split_none_right hsplit h2 hnr
    · simp only [LLBCSharp.Ty.noRawPtrRegions] at hnr
      simp only [noNestedRefMutSplit, Bool.and_eq_true] at hnoNested
      rcases hnoNested with ⟨⟨hn1, hn2⟩, hn_sub⟩
      obtain ⟨hR1, hR2, hRs, _, _, _, ha1', ha2', has'⟩ := refMut_both_some_regions hρ hdisj hsub h1 h2 hn1 hn2
      dsimp only [ProjResMut]; simp only [hRs, hR1, hR2, Bool.false_eq_true, ↓reduceIte, has', ha1', ha2']
      cases v_llbc <;> try (iintro Hf; iexfalso; iexact Hf)
      iintro H; icases (ih hsub hnr hn_sub) $$ H with ⟨%gb₁, %gb₂, %hsp_sub, H₁, H₂⟩
      iexists gb₁, gb₂; isplit; · ipureintro; unfold LLBCSharp.splitGB; simp only [h1, h2, hR1, hR2, Bool.not_false, Bool.and_self, ↓reduceIte]; exact hsp_sub
      isplitl [H₁]; · iexact H₁
      iexact H₂
  | pair a b iha ihb =>
    intro hnr hnoNested
    obtain ⟨a₁, b₁, a₂, b₂, rfl, rfl, ha, hb⟩ := LLBCSharp.isProjMaskSplit_pair hsplit
    cases h1 : LLBCSharp.giveBackDataTy? R₁ (.pair a₁ b₁); · exact projResMut_split_none_left hsplit h1 hnr
    cases h2 : LLBCSharp.giveBackDataTy? R₂ (.pair a₂ b₂); · exact projResMut_split_none_right hsplit h2 hnr
    · simp only [LLBCSharp.Ty.noRawPtrRegions, Bool.and_eq_true] at hnr
      simp only [noNestedRefMutSplit, Bool.and_eq_true] at hnoNested
      have hs0 : (LLBCSharp.giveBackDataTy? Rs (.pair a b)).isSome = Bool.true := by
        have := giveBackDataTy?_isSome_of_isProjMaskSplit hsplit; simp [h1, h2] at this; exact this
      iintro H
      icases (projResMut_pair_fields_split ha hb hs0) $$ H with ⟨%v₀, %v₁, %dl, %dr, %hf, Hl, Hr⟩
      rcases hf with ⟨rfl, hfields⟩
      icases (iha ha hnr.1 hnoNested.1) $$ Hl with ⟨%l₁, %l₂, %hspL, Hl₁, Hl₂⟩
      icases (ihb hb hnr.2 hnoNested.2) $$ Hr with ⟨%r₁, %r₂, %hspR, Hr₁, Hr₂⟩
      obtain ⟨d₁, hd₁⟩ := combinePairGB_some_exists h1 l₁ r₁
      obtain ⟨d₂, hd₂⟩ := combinePairGB_some_exists h2 l₂ r₂
      have hsp_pair : LLBCSharp.splitGB R₁ R₂ (.pair a₁ b₁) (.pair a₂ b₂) (.pair a b) gb = some (d₁, d₂) := by
        unfold LLBCSharp.splitGB; simp only [h1, h2]
        cases hL : (LLBCSharp.giveBackDataTy? R₁ a₁).isSome || (LLBCSharp.giveBackDataTy? R₂ a₂).isSome <;>
          cases hR : (LLBCSharp.giveBackDataTy? R₁ b₁).isSome || (LLBCSharp.giveBackDataTy? R₂ b₂).isSome
        · simp [hL, hR] at hfields
        · simp only [hL, hR, Bool.false_and, Bool.not_false, Bool.and_true, _root_.true_and] at hfields; rcases hfields with ⟨_, rfl, rfl⟩
          have ha1 : LLBCSharp.giveBackDataTy? R₁ a₁ = none := by cases hh : LLBCSharp.giveBackDataTy? R₁ a₁ <;> simp_all
          have ha2 : LLBCSharp.giveBackDataTy? R₂ a₂ = none := by cases hh : LLBCSharp.giveBackDataTy? R₂ a₂ <;> simp_all
          unfold LLBCSharp.splitGB at hspL; simp only [ha1, ha2] at hspL; cases hspL; simp [hspR, hd₁, hd₂]
        · simp only [hL, hR, Bool.and_false, ↓reduceIte, Bool.not_false, Bool.and_true] at hfields; rcases hfields with ⟨rfl, rfl⟩
          have hb1 : LLBCSharp.giveBackDataTy? R₁ b₁ = none := by cases hh : LLBCSharp.giveBackDataTy? R₁ b₁ <;> simp_all
          have hb2 : LLBCSharp.giveBackDataTy? R₂ b₂ = none := by cases hh : LLBCSharp.giveBackDataTy? R₂ b₂ <;> simp_all
          unfold LLBCSharp.splitGB at hspR; simp only [hb1, hb2] at hspR; cases hspR; simp [hspL, hd₁, hd₂]
        · simp only [hL, hR, Bool.and_self, ↓reduceIte] at hfields; subst hfields; simp [hspL, hspR, hd₁, hd₂]
      iexists d₁, d₂; isplit; · ipureintro; exact hsp_pair
      isplitl [Hl₁ Hr₁]
      · iapply (projResMut_pair_of_combinePairGB (by simp [h1]) hd₁); isplitl [Hl₁]; · iexact Hl₁
        iexact Hr₁
      · iapply (projResMut_pair_of_combinePairGB (by simp [h2]) hd₂); isplitl [Hl₂]; · iexact Hl₂
        iexact Hr₂
  | sum a b iha ihb =>
    intro hnr hnoNested
    obtain ⟨a₁, b₁, a₂, b₂, rfl, rfl, ha, hb⟩ := LLBCSharp.isProjMaskSplit_sum hsplit
    cases h1 : LLBCSharp.giveBackDataTy? R₁ (.sum a₁ b₁); · exact projResMut_split_none_left hsplit h1 hnr
    cases h2 : LLBCSharp.giveBackDataTy? R₂ (.sum a₂ b₂); · exact projResMut_split_none_right hsplit h2 hnr
    · have h0 : (LLBCSharp.giveBackDataTy? Rs (.sum a b)).isSome = Bool.true := by
        have := giveBackDataTy?_isSome_of_isProjMaskSplit hsplit; simp [h1, h2] at this; exact this
      cases hs : LLBCSharp.giveBackDataTy? Rs (.sum a b) with
      | none => simp [hs] at h0
      | some _ =>
        simp only [LLBCSharp.Ty.noRawPtrRegions, Bool.and_eq_true] at hnr
        simp only [noNestedRefMutSplit, Bool.and_eq_true] at hnoNested
        dsimp only [ProjResMut]; rw [hs, h1, h2]
        cases v_llbc <;> cases gb <;> try (iintro Hf; iexfalso; iexact Hf)
        · iintro H; icases (iha ha hnr.1 hnoNested.1) $$ H with ⟨%x₁, %x₂, %hsp_a, H₁, H₂⟩
          iexists (.inl x₁), (.inl x₂); isplit; · ipureintro; unfold LLBCSharp.splitGB; simp [h1, h2, hsp_a]
          isplitl [H₁]; · iexact H₁
          iexact H₂
        · iintro H; icases (ihb hb hnr.2 hnoNested.2) $$ H with ⟨%y₁, %y₂, %hsp_b, H₁, H₂⟩
          iexists (.inr y₁), (.inr y₂); isplit; · ipureintro; unfold LLBCSharp.splitGB; simp [h1, h2, hsp_b]
          isplitl [H₁]; · iexact H₁
          iexact H₂
  | adt s =>
    intro hnr _
    obtain ⟨h₁, h₂⟩ := LLBCSharp.isProjMaskSplit_eqUpToRegions hsplit
    cases h₁ with | @adt _ s₁ hs₁ => cases h₂ with | @adt _ s₂ hs₂ =>
    cases h1 : LLBCSharp.giveBackDataTy? R₁ (.adt s₁); · exact projResMut_split_none_left hsplit h1 hnr
    cases h2 : LLBCSharp.giveBackDataTy? R₂ (.adt s₂); · exact projResMut_split_none_right hsplit h2 hnr
    · obtain ⟨_, _, _, hm_args⟩ := isProjMaskSplit_adt_decomp hsplit
      dsimp only [ProjResMut]
      cases ha0 : (LLBCSharp.giveBackDataTyList? Rs s.typeArgs).isNone
      · simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte]; iintro Hf; iexfalso; iexact Hf
      · have harg_s1 : LLBC.TyList.EqUpToRegions s.typeArgs s₁.typeArgs := by cases hs₁; assumption
        have harg_s2 : LLBC.TyList.EqUpToRegions s.typeArgs s₂.typeArgs := by cases hs₂; assumption
        have hargs_12 := (giveBackDataTyList?_none_of_maskSplit harg_s1 harg_s2 hm_args).mp (Option.isNone_iff_eq_none.mp ha0)
        have ha1_none : (LLBCSharp.giveBackDataTyList? R₁ s₁.typeArgs).isNone = Bool.true := Option.isNone_iff_eq_none.mpr hargs_12.1
        have ha2_none : (LLBCSharp.giveBackDataTyList? R₂ s₂.typeArgs).isNone = Bool.true := Option.isNone_iff_eq_none.mpr hargs_12.2
        obtain ⟨hdisj, hnd_m, hsub1, hsub2, hfilt, hperm, hne1, hne2, _, he1, he2, hnes⟩ :=
          adt_both_some_idx_props hsplit h1 h2 hargs_12.1 hargs_12.2
        simp only [hnes, he1, he2, ha1_none, ha2_none, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        have adt_split_aux : ∀ {s_llbc} (entry : LLBC.Iris.SemAdtEntry hlc GF s_llbc) key,
            iprop(⌜LLBC.AdtSpec.EqUpToRegions s_llbc s⌝ ∗ adtMutProjList γt Rs s entry key gb) ⊢
              ∃ gb₁ gb₂, ⌜LLBCSharp.splitGB R₁ R₂ (.adt s₁) (.adt s₂) (.adt s) gb = some (gb₁, gb₂)⌝ ∗
                (⌜LLBC.AdtSpec.EqUpToRegions s_llbc s₁⌝ ∗ adtMutProjList γt R₁ s₁ entry key gb₁) ∗
                (⌜LLBC.AdtSpec.EqUpToRegions s_llbc s₂⌝ ∗ adtMutProjList γt R₂ s₂ entry key gb₂) := by
          intro s_llbc entry key; dsimp only [adtMutProjList]
          cases hpeel : peelAdtGB (adtMutBackIdxs Rs s) gb with
          | none => iintro ⟨_, Hf⟩; iexfalso; iexact Hf
          | some pairs =>
            obtain ⟨hfst, _⟩ := peelAdtGB_eq_some_props hpeel
            obtain ⟨hzip₁, hzip₂, hlen₁, hlen₂, hperm_p⟩ := split_adt_perm hdisj hnd_m hsub1 hsub2 hperm hfst
            let vals₁ := (pairs.filter fun p => (adtMutBackIdxs R₁ s₁).contains p.1).map Prod.snd
            let vals₂ := (pairs.filter fun p => (adtMutBackIdxs R₂ s₂).contains p.1).map Prod.snd
            obtain ⟨d₁, hb1⟩ := buildAdtGB_eq_some_of_ne_nil (l := vals₁) fun h =>
              hne1 (List.eq_nil_of_length_eq_zero (by rw [← hlen₁]; change vals₁.length = 0; rw [h]; rfl))
            obtain ⟨d₂, hb2⟩ := buildAdtGB_eq_some_of_ne_nil (l := vals₂) fun h =>
              hne2 (List.eq_nil_of_length_eq_zero (by rw [← hlen₂]; change vals₂.length = 0; rw [h]; rfl))
            have hpeel₁ := peelAdtGB_buildAdtGB_eq hne1 hlen₁.symm hb1
            have hpeel₂ := peelAdtGB_buildAdtGB_eq hne2 hlen₂.symm hb2
            have hsp_adt : LLBCSharp.splitGB R₁ R₂ (.adt s₁) (.adt s₂) (.adt s) gb = some (d₁, d₂) := by
              unfold LLBCSharp.splitGB; simp only [h1, h2, ha1_none, ha2_none, Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
              rw [← adtMutBackIdxs_eq_GB, ← adtMutBackIdxs_eq_GB, hfilt, ← peelAdtGB_eq_Data, hpeel]; dsimp only; rw [hb1, hb2]
            iintro ⟨%heq_s, Hlist⟩; iexists d₁, d₂; isplit; · ipureintro; exact hsp_adt
            rw [hpeel₁, hpeel₂]
            have Hsplit_list : ([∗list] p ∈ pairs, entry.adtProj p.1 γt key p.2) ⊢
                ([∗list] p ∈ (adtMutBackIdxs R₁ s₁).zip vals₁, entry.adtProj p.1 γt key p.2) ∗
                ([∗list] p ∈ (adtMutBackIdxs R₂ s₂).zip vals₂, entry.adtProj p.1 γt key p.2) := by
              rw [hzip₁, hzip₂]; exact (BI.BigSepL.bigSepL_perm hperm_p.symm).mp.trans BI.BigSepL.bigSepL_append.mp
            icases Hsplit_list $$ Hlist with ⟨H₁, H₂⟩
            isplitl [H₁]; · { isplit; · { ipureintro; exact heq_s.trans hs₁ }; iexact H₁ }
            isplit; · ipureintro; exact heq_s.trans hs₂
            iexact H₂
        cases v_llbc <;> try (iintro Hf; iexfalso; iexact Hf)
        · exact adt_split_aux _ _
        · exact adt_split_aux _ _

theorem ProjResMut_split_flatMut {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    {γt : LLBC.ThreadId} {Rs R₁ R₂ : List LLBCSharp.RegionVar}
    {τ τ₁ τ₂ : LLBCSharp.Ty} {v_llbc : LLBC.Val} {gb : DataVal}
    (hsplit : LLBCSharp.isProjMaskSplit τ Rs τ₁ R₁ τ₂ R₂ = Bool.true)
    (hnr : τ.noRawPtrRegions = Bool.true) (hflat : τ.flatMut = Bool.true) :
    ProjResMut (GF := GF) γt Rs τ v_llbc gb ⊢
      ∃ gb₁ gb₂, ⌜LLBCSharp.splitGB R₁ R₂ τ₁ τ₂ τ gb = some (gb₁, gb₂)⌝ ∗
        ProjResMut γt R₁ τ₁ v_llbc gb₁ ∗ ProjResMut γt R₂ τ₂ v_llbc gb₂ :=
  let h := LLBCSharp.isProjMaskSplit_eqUpToRegions hsplit
  ProjResMut_split hsplit hnr (noNestedRefMutSplit_of_flatMut hflat h.1 h.2)

private theorem projResMut_merge_none_left {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {γt : LLBC.ThreadId} {Rs R₁ R₂ : List LLBCSharp.RegionVar}
    {τ τ₁ τ₂ : LLBCSharp.Ty} {v_llbc : LLBC.Val} {gb₁ gb₂ : DataVal}
    (hsplit : LLBCSharp.isProjMaskSplit τ Rs τ₁ R₁ τ₂ R₂ = Bool.true)
    (hn₁ : LLBCSharp.giveBackDataTy? R₁ τ₁ = none) (hnr : τ.noRawPtrRegions = Bool.true) :
    ProjResMut (GF := GF) γt R₁ τ₁ v_llbc gb₁ ∗ ProjResMut γt R₂ τ₂ v_llbc gb₂ ⊢
      ∃ gb, ⌜LLBCSharp.mergeGB R₁ R₂ τ₁ τ₂ τ gb₁ gb₂ = some gb⌝ ∗ ProjResMut γt Rs τ v_llbc gb := by
  cases h2 : LLBCSharp.giveBackDataTy? R₂ τ₂
  · iintro _; iexists (.lit .unit); isplit; · ipureintro; unfold LLBCSharp.mergeGB; simp [hn₁, h2]
    rw [ProjResMut_of_giveBackDataTy?_none ((giveBackDataTy?_none_of_isProjMaskSplit hsplit).mpr ⟨hn₁, h2⟩)]; ipureintro; rfl
  · have heqv := ProjResMut_equiv_of_isProjMaskSplit_none_left (GF := GF) (γt := γt) (v_llbc := v_llbc) (gb := gb₂) hsplit hn₁ hnr
    iintro ⟨_, H₂⟩; iexists gb₂; isplit; · ipureintro; unfold LLBCSharp.mergeGB; simp [hn₁, h2]
    iapply heqv.mpr; iexact H₂

private theorem projResMut_merge_none_right {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {γt : LLBC.ThreadId} {Rs R₁ R₂ : List LLBCSharp.RegionVar}
    {τ τ₁ τ₂ : LLBCSharp.Ty} {v_llbc : LLBC.Val} {gb₁ gb₂ : DataVal}
    (hsplit : LLBCSharp.isProjMaskSplit τ Rs τ₁ R₁ τ₂ R₂ = Bool.true)
    (hn₂ : LLBCSharp.giveBackDataTy? R₂ τ₂ = none) (hnr : τ.noRawPtrRegions = Bool.true) :
    ProjResMut (GF := GF) γt R₁ τ₁ v_llbc gb₁ ∗ ProjResMut γt R₂ τ₂ v_llbc gb₂ ⊢
      ∃ gb, ⌜LLBCSharp.mergeGB R₁ R₂ τ₁ τ₂ τ gb₁ gb₂ = some gb⌝ ∗ ProjResMut γt Rs τ v_llbc gb := by
  cases h1 : LLBCSharp.giveBackDataTy? R₁ τ₁
  · iintro _; iexists (.lit .unit); isplit; · ipureintro; unfold LLBCSharp.mergeGB; simp [h1, hn₂]
    rw [ProjResMut_of_giveBackDataTy?_none ((giveBackDataTy?_none_of_isProjMaskSplit hsplit).mpr ⟨h1, hn₂⟩)]; ipureintro; rfl
  · have heqv := ProjResMut_equiv_of_isProjMaskSplit_none_right (GF := GF) (γt := γt) (v_llbc := v_llbc) (gb := gb₁) hsplit hn₂ hnr
    iintro ⟨H₁, _⟩; iexists gb₁; isplit; · ipureintro; unfold LLBCSharp.mergeGB; simp [h1, hn₂]
    iapply heqv.mpr; iexact H₁

private theorem bi_sep_four_entails {PROP : Type _} [BI PROP] {P₁ Q₁ P₂ Q₂ R₁ R₂ G : PROP}
    (h1 : P₁ ∗ P₂ ⊢ R₁) (h2 : Q₁ ∗ Q₂ ⊢ R₂) (h3 : R₁ ∗ R₂ ⊢ G) :
    ((P₁ ∗ Q₁) ∗ P₂) ∗ Q₂ ⊢ G := by
  iintro ⟨⟨⟨Hp1, Hq1⟩, Hp2⟩, Hq2⟩; iapply h3
  isplitl [Hp1 Hp2]; · { iapply h1; isplitl [Hp1]; · { iexact Hp1 }; iexact Hp2 }
  iapply h2; isplitl [Hq1]; · { iexact Hq1 }; iexact Hq2

private theorem mergeGB_pair_branch {R₁ R₂ Rs : List LLBCSharp.RegionVar}
    {a₁ a₂ a : LLBCSharp.Ty} (l₁ l₂ : Option DataVal) (dl : DataVal)
    (ha : LLBCSharp.isProjMaskSplit a Rs a₁ R₁ a₂ R₂ = Bool.true) :
    (l₁.isSome = Bool.true ↔ (LLBCSharp.giveBackDataTy? R₁ a₁).isSome = Bool.true) →
    (l₂.isSome = Bool.true ↔ (LLBCSharp.giveBackDataTy? R₂ a₂).isSome = Bool.true) →
    LLBCSharp.mergeGB R₁ R₂ a₁ a₂ a (l₁.getD (.lit .unit)) (l₂.getD (.lit .unit)) = some dl →
    (match l₁, l₂ with
      | none, none => some none
      | _, _ => (LLBCSharp.mergeGB R₁ R₂ a₁ a₂ a (l₁.getD (.lit .unit)) (l₂.getD (.lit .unit))).map some) =
      some (if (LLBCSharp.giveBackDataTy? Rs a).isSome then some dl else none) := by
  intro hL1 hL2 hmgL; have hga := giveBackDataTy?_isSome_of_isProjMaskSplit ha
  cases l₁ <;> cases l₂
  · have ha1 : LLBCSharp.giveBackDataTy? R₁ a₁ = none := by cases hh : LLBCSharp.giveBackDataTy? R₁ a₁ <;> simp_all
    have ha2 : LLBCSharp.giveBackDataTy? R₂ a₂ = none := by cases hh : LLBCSharp.giveBackDataTy? R₂ a₂ <;> simp_all
    simp [(giveBackDataTy?_none_of_isProjMaskSplit ha).mpr ⟨ha1, ha2⟩]
  · simp only [Option.getD] at hmgL; simp [hga, hL2.mp rfl, hmgL]
  · simp only [Option.getD] at hmgL; simp [hga, hL1.mp rfl, hmgL]
  · simp only [Option.getD] at hmgL; simp [hga, hL1.mp rfl, hmgL]

theorem ProjResMut_merge {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    {γt : LLBC.ThreadId} {Rs R₁ R₂ : List LLBCSharp.RegionVar}
    {τ τ₁ τ₂ : LLBCSharp.Ty} {v_llbc : LLBC.Val} {gb₁ gb₂ : DataVal}
    (hsplit : LLBCSharp.isProjMaskSplit τ Rs τ₁ R₁ τ₂ R₂ = Bool.true)
    (hnr : τ.noRawPtrRegions = Bool.true)
    (hnoNested : noNestedRefMutSplit R₁ R₂ τ₁ τ₂ = Bool.true) :
    ProjResMut (GF := GF) γt R₁ τ₁ v_llbc gb₁ ∗ ProjResMut γt R₂ τ₂ v_llbc gb₂ ⊢
      ∃ gb, ⌜LLBCSharp.mergeGB R₁ R₂ τ₁ τ₂ τ gb₁ gb₂ = some gb⌝ ∗ ProjResMut γt Rs τ v_llbc gb := by
  revert hnr hnoNested
  induction τ generalizing τ₁ τ₂ v_llbc gb₁ gb₂ with
  | bool | int | unit | rawPtr _ | unsafeCell _ | ref _ _ =>
    intro hnr _; obtain ⟨h₁, _⟩ := LLBCSharp.isProjMaskSplit_eqUpToRegions hsplit
    exact projResMut_merge_none_left hsplit (by cases h₁; rfl) hnr
  | refMut ρ a ih =>
    intro hnr hnoNested
    obtain ⟨ρ₁, a₁, ρ₂, a₂, rfl, rfl, hρ, hdisj, hsub⟩ := LLBCSharp.isProjMaskSplit_refMut hsplit
    cases h1 : LLBCSharp.giveBackDataTy? R₁ (.refMut ρ₁ a₁); · exact projResMut_merge_none_left hsplit h1 hnr
    cases h2 : LLBCSharp.giveBackDataTy? R₂ (.refMut ρ₂ a₂); · exact projResMut_merge_none_right hsplit h2 hnr
    · simp only [LLBCSharp.Ty.noRawPtrRegions] at hnr
      simp only [noNestedRefMutSplit, Bool.and_eq_true] at hnoNested
      rcases hnoNested with ⟨⟨hn1, hn2⟩, hn_sub⟩
      obtain ⟨hR1, hR2, hRs, _, _, _, ha1', ha2', has'⟩ := refMut_both_some_regions hρ hdisj hsub h1 h2 hn1 hn2
      dsimp only [ProjResMut]; simp only [hRs, hR1, hR2, Bool.false_eq_true, ↓reduceIte, has', ha1', ha2']
      cases v_llbc <;> try (iintro ⟨Hf, _⟩; iexfalso; iexact Hf)
      iintro H; icases (ih hsub hnr hn_sub) $$ H with ⟨%gb, %hmg_sub, H_out⟩
      iexists gb; isplit; · ipureintro; unfold LLBCSharp.mergeGB; simp only [h1, h2, hR1, hR2, Bool.not_false, Bool.and_self, ↓reduceIte]; exact hmg_sub
      iexact H_out
  | pair a b iha ihb =>
    intro hnr hnoNested
    obtain ⟨a₁, b₁, a₂, b₂, rfl, rfl, ha, hb⟩ := LLBCSharp.isProjMaskSplit_pair hsplit
    cases h1 : LLBCSharp.giveBackDataTy? R₁ (.pair a₁ b₁); · exact projResMut_merge_none_left hsplit h1 hnr
    cases h2 : LLBCSharp.giveBackDataTy? R₂ (.pair a₂ b₂); · exact projResMut_merge_none_right hsplit h2 hnr
    · simp only [LLBCSharp.Ty.noRawPtrRegions, Bool.and_eq_true] at hnr
      simp only [noNestedRefMutSplit, Bool.and_eq_true] at hnoNested
      have hs0 : (LLBCSharp.giveBackDataTy? Rs (.pair a b)).isSome = Bool.true := by
        have := giveBackDataTy?_isSome_of_isProjMaskSplit hsplit; simp [h1, h2] at this; exact this
      cases hs_eq : LLBCSharp.giveBackDataTy? Rs (.pair a b) with
      | none => simp [hs_eq] at hs0
      | some _ =>
        iintro ⟨H₁, H₂⟩
        icases (projResMut_pair_to_splitRegGBsPair (by simp [h1])) $$ H₁ with ⟨%v₀, %v₁, %hv1, %hp1, Hl₁, Hr₁⟩; subst hv1
        icases (projResMut_pair_to_splitRegGBsPair (by simp [h2])) $$ H₂ with ⟨%v₀', %v₁', %hv2, %hp2, Hl₂, Hr₂⟩; cases hv2
        rcases hp1 with ⟨hn1_lr, hL1_iff, hR1_iff⟩; rcases hp2 with ⟨hn2_lr, hL2_iff, hR2_iff⟩
        istop; refine bi_sep_four_entails (iha ha hnr.1 hnoNested.1) (ihb hb hnr.2 hnoNested.2) ?_
        iintro ⟨⟨%dl, %hmgL, Hl⟩, ⟨%dr, %hmgR, Hr⟩⟩
        obtain ⟨d, hd⟩ := combinePairGB_some_exists hs_eq dl dr
        have hmg_pair : LLBCSharp.mergeGB R₁ R₂ (.pair a₁ b₁) (.pair a₂ b₂) (.pair a b) gb₁ gb₂ = some d := by
          unfold LLBCSharp.mergeGB; simp only [h1, h2]
          cases hs1 : LLBCSharp.splitRegGBsPair R₁ a₁ b₁ gb₁ with | mk l₁ r₁ =>
          cases hs2 : LLBCSharp.splitRegGBsPair R₂ a₂ b₂ gb₂ with | mk l₂ r₂ =>
          rw [hs1] at hn1_lr hL1_iff hR1_iff hmgL hmgR; rw [hs2] at hn2_lr hL2_iff hR2_iff hmgL hmgR
          dsimp only at hn1_lr hL1_iff hR1_iff hn2_lr hL2_iff hR2_iff hmgL hmgR ⊢
          have hfalse : ((l₁.isNone && r₁.isNone) || (l₂.isNone && r₂.isNone)) = Bool.false := by
            simp only [Bool.not_eq_true'] at hn1_lr hn2_lr; simp [hn1_lr, hn2_lr]
          simp only [hfalse, Bool.false_eq_true, ↓reduceIte]
          have hml := mergeGB_pair_branch l₁ l₂ dl ha hL1_iff hL2_iff hmgL
          have hmr := mergeGB_pair_branch r₁ r₂ dr hb hR1_iff hR2_iff hmgR
          simp only [Option.getD] at hmgL hmgR
          cases l₁ <;> cases l₂ <;> cases r₁ <;> cases r₂ <;>
            (try simp only [Option.getD] at hml hmr ⊢
             try rw [hmgL, Option.map_some] at hml ⊢
             try rw [hmgR, Option.map_some] at hmr ⊢
             try dsimp only at hml hmr ⊢
             exact ((congrArg (fun x => LLBCSharp.combinePairGB x _) (Option.some.inj hml)).trans
               (congrArg (LLBCSharp.combinePairGB _) (Option.some.inj hmr))).trans hd)
        iexists d; isplit; · ipureintro; exact hmg_pair
        iapply (projResMut_pair_of_combinePairGB hs0 hd); isplitl [Hl]; · iexact Hl
        iexact Hr
  | sum a b iha ihb =>
    intro hnr hnoNested
    obtain ⟨a₁, b₁, a₂, b₂, rfl, rfl, ha, hb⟩ := LLBCSharp.isProjMaskSplit_sum hsplit
    cases h1 : LLBCSharp.giveBackDataTy? R₁ (.sum a₁ b₁); · exact projResMut_merge_none_left hsplit h1 hnr
    cases h2 : LLBCSharp.giveBackDataTy? R₂ (.sum a₂ b₂); · exact projResMut_merge_none_right hsplit h2 hnr
    · have h0 : (LLBCSharp.giveBackDataTy? Rs (.sum a b)).isSome = Bool.true := by
        have := giveBackDataTy?_isSome_of_isProjMaskSplit hsplit; simp [h1, h2] at this; exact this
      cases hs : LLBCSharp.giveBackDataTy? Rs (.sum a b) with
      | none => simp [hs] at h0
      | some _ =>
        simp only [LLBCSharp.Ty.noRawPtrRegions, Bool.and_eq_true] at hnr
        simp only [noNestedRefMutSplit, Bool.and_eq_true] at hnoNested
        dsimp only [ProjResMut]; rw [hs, h1, h2]
        cases v_llbc <;> try (iintro ⟨Hf, _⟩; iexfalso; iexact Hf)
        · cases gb₁ <;> try (iintro ⟨Hf, _⟩; iexfalso; iexact Hf)
          cases gb₂ <;> try (iintro ⟨_, Hf⟩; iexfalso; iexact Hf)
          iintro H; icases (iha ha hnr.1 hnoNested.1) $$ H with ⟨%x, %hmg_a, H_out⟩
          iexists (.inl x); isplit; · ipureintro; unfold LLBCSharp.mergeGB; simp [h1, h2, hmg_a]
          iexact H_out
        · cases gb₁ <;> try (iintro ⟨Hf, _⟩; iexfalso; iexact Hf)
          cases gb₂ <;> try (iintro ⟨_, Hf⟩; iexfalso; iexact Hf)
          iintro H; icases (ihb hb hnr.2 hnoNested.2) $$ H with ⟨%y, %hmg_b, H_out⟩
          iexists (.inr y); isplit; · ipureintro; unfold LLBCSharp.mergeGB; simp [h1, h2, hmg_b]
          iexact H_out
  | adt s =>
    intro hnr _
    obtain ⟨h₁, h₂⟩ := LLBCSharp.isProjMaskSplit_eqUpToRegions hsplit
    cases h₁ with | @adt _ s₁ hs₁ => cases h₂ with | @adt _ s₂ hs₂ =>
    cases h1 : LLBCSharp.giveBackDataTy? R₁ (.adt s₁); · exact projResMut_merge_none_left hsplit h1 hnr
    cases h2 : LLBCSharp.giveBackDataTy? R₂ (.adt s₂); · exact projResMut_merge_none_right hsplit h2 hnr
    · obtain ⟨_, _, _, hm_args⟩ := isProjMaskSplit_adt_decomp hsplit
      dsimp only [ProjResMut]
      cases ha1 : (LLBCSharp.giveBackDataTyList? R₁ s₁.typeArgs).isNone
      · simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte]; iintro ⟨Hf, _⟩; iexfalso; iexact Hf
      cases ha2 : (LLBCSharp.giveBackDataTyList? R₂ s₂.typeArgs).isNone
      · simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte]; iintro ⟨_, Hf⟩; iexfalso; iexact Hf
      · have ha1_none := Option.isNone_iff_eq_none.mp ha1; have ha2_none := Option.isNone_iff_eq_none.mp ha2
        have harg_s1 : LLBC.TyList.EqUpToRegions s.typeArgs s₁.typeArgs := by cases hs₁; assumption
        have harg_s2 : LLBC.TyList.EqUpToRegions s.typeArgs s₂.typeArgs := by cases hs₂; assumption
        have ha0 : (LLBCSharp.giveBackDataTyList? Rs s.typeArgs).isNone = Bool.true :=
          Option.isNone_iff_eq_none.mpr ((giveBackDataTyList?_none_of_maskSplit harg_s1 harg_s2 hm_args).mpr ⟨ha1_none, ha2_none⟩)
        obtain ⟨_, hnd_m, _, _, hfilt, hperm, _, _, hne_s, he1, he2, hnes⟩ :=
          adt_both_some_idx_props hsplit h1 h2 ha1_none ha2_none
        simp only [hnes, he1, he2, ha0, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        have adt_merge_aux : ∀ {s_llbc} (entry : LLBC.Iris.SemAdtEntry hlc GF s_llbc) key,
            iprop((⌜LLBC.AdtSpec.EqUpToRegions s_llbc s₁⌝ ∗ adtMutProjList γt R₁ s₁ entry key gb₁) ∗
                  (⌜LLBC.AdtSpec.EqUpToRegions s_llbc s₂⌝ ∗ adtMutProjList γt R₂ s₂ entry key gb₂)) ⊢
              ∃ gb, ⌜LLBCSharp.mergeGB R₁ R₂ (.adt s₁) (.adt s₂) (.adt s) gb₁ gb₂ = some gb⌝ ∗
                ⌜LLBC.AdtSpec.EqUpToRegions s_llbc s⌝ ∗ adtMutProjList γt Rs s entry key gb := by
          intro s_llbc entry key; dsimp only [adtMutProjList]
          cases hp1 : peelAdtGB (adtMutBackIdxs R₁ s₁) gb₁ with
          | none => iintro ⟨⟨_, Hf⟩, _⟩; iexfalso; iexact Hf
          | some p₁ =>
            cases hp2 : peelAdtGB (adtMutBackIdxs R₂ s₂) gb₂ with
            | none => iintro ⟨_, ⟨_, Hf⟩⟩; iexfalso; iexact Hf
            | some p₂ =>
              obtain ⟨hfst₁, _⟩ := peelAdtGB_eq_some_props hp1; obtain ⟨hfst₂, _⟩ := peelAdtGB_eq_some_props hp2
              obtain ⟨vals, hmap, hlen, hperm_out⟩ := merge_adt_mapM_perm hnd_m hperm hfst₁ hfst₂
              obtain ⟨d, hb⟩ := buildAdtGB_eq_some_of_ne_nil (l := vals) fun h =>
                hne_s (List.eq_nil_of_length_eq_zero (by rw [← hlen, h]; rfl))
              have hpeel_d := peelAdtGB_buildAdtGB_eq hne_s hlen.symm hb
              have hmg_adt : LLBCSharp.mergeGB R₁ R₂ (.adt s₁) (.adt s₂) (.adt s) gb₁ gb₂ = some d := by
                unfold LLBCSharp.mergeGB; simp only [h1, h2, ha1, ha2, Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
                rw [← adtMutBackIdxs_eq_GB, ← adtMutBackIdxs_eq_GB, ← peelAdtGB_eq_Data, ← peelAdtGB_eq_Data, hp1, hp2]
                dsimp only; rw [hfilt, hmap]; exact hb
              iintro ⟨⟨%heq₁, Hl₁⟩, ⟨_, Hl₂⟩⟩; iexists d
              isplit; · ipureintro; exact hmg_adt
              isplit; · ipureintro; exact heq₁.trans hs₁.symm
              rw [hpeel_d]
              have Hcomb : ([∗list] p ∈ p₁, entry.adtProj p.1 γt key p.2) ∗ ([∗list] p ∈ p₂, entry.adtProj p.1 γt key p.2) ⊢
                  [∗list] p ∈ (adtMutBackIdxs Rs s).zip vals, entry.adtProj p.1 γt key p.2 :=
                BI.BigSepL.bigSepL_append.mpr.trans (BI.BigSepL.bigSepL_perm hperm_out.symm).mp
              iapply Hcomb; isplitl [Hl₁]; · iexact Hl₁
              iexact Hl₂
        cases v_llbc <;> try (iintro ⟨Hf, _⟩; iexfalso; iexact Hf)
        · exact adt_merge_aux _ _
        · exact adt_merge_aux _ _

theorem ProjResMut_merge_flatMut {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    {γt : LLBC.ThreadId} {Rs R₁ R₂ : List LLBCSharp.RegionVar}
    {τ τ₁ τ₂ : LLBCSharp.Ty} {v_llbc : LLBC.Val} {gb₁ gb₂ : DataVal}
    (hsplit : LLBCSharp.isProjMaskSplit τ Rs τ₁ R₁ τ₂ R₂ = Bool.true)
    (hnr : τ.noRawPtrRegions = Bool.true) (hflat : τ.flatMut = Bool.true) :
    ProjResMut (GF := GF) γt R₁ τ₁ v_llbc gb₁ ∗ ProjResMut γt R₂ τ₂ v_llbc gb₂ ⊢
      ∃ gb, ⌜LLBCSharp.mergeGB R₁ R₂ τ₁ τ₂ τ gb₁ gb₂ = some gb⌝ ∗ ProjResMut γt Rs τ v_llbc gb :=
  let h := LLBCSharp.isProjMaskSplit_eqUpToRegions hsplit
  ProjResMut_merge hsplit hnr (noNestedRefMutSplit_of_flatMut hflat h.1 h.2)

end LeanDev.LLBCSharp.IrisWP
